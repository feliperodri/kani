// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Several loops and nested loops, without exposure slots and without pointers created from
//! integers: Kani's contract check along paths that enter several loops.
//!
//! The run's loop executions are `lx` (each the heads of one execution: its entry, then the end
//! of each iteration), placed by `lp`: at top level (`(-1, 0)`) or inside iteration `t` of
//! execution `j` (`(j, t)`), executions in one place in order (`lx_ok`). A path of the check
//! (`cfrom`) runs the code from a state through a context (the whole run, or one iteration of
//! an execution): to the entry of the next execution in that context, where it takes the
//! snapshot, then from the head state at the head its plan picks; through that iteration, which
//! ends at the latch check, or, at the last head, on after the execution.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{WatchedSlot, slot_empty_fn, WATCHED_OK, WATCHED_UNKNOWN_TAG};
use crate::watched_compose::{no_int, no_int_ev};
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kloop::*;
use crate::watched_kloopr::*;
use crate::watched_kwild::*;
use crate::watched_kperm::*;
use crate::watched_kinst::*;
use crate::watched_knoexp::*;
use crate::watched_kcontract::*;
use crate::watched_kcontractr::*;
use crate::watched_kloops::*;
use crate::watched_kframes::*;

verus! {

// =============================================================================================
// The check's paths
// =============================================================================================

/// A context of a path: the whole run (`id < 0`), or iteration `it` of loop execution `id`,
/// whose snapshot is `snap` (the latch check compares with it).
pub struct CCtx {
    pub id: int,
    pub it: int,
    pub snap: KState,
}

/// Where a context ends: the run's end, or the iteration's latch.
pub open spec fn cend_of(evs: Seq<TEv>, lx: Seq<Seq<nat>>, c: CCtx) -> nat {
    if c.id < 0 {
        evs.len()
    } else {
        lx[c.id][c.it + 1]
    }
}

/// Loop execution `i` runs in context `c`.
pub open spec fn cin(lp: Seq<(int, int)>, i: int, c: CCtx) -> bool {
    lp[i].0 == c.id && (c.id < 0 || lp[i].1 == c.it)
}

/// The loop executions of a run: each has heads; one inside an iteration runs between that
/// iteration's head and latch; executions in one place are in order.
pub open spec fn lx_ok(evs: Seq<TEv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>) -> bool {
    &&& lp.len() == lx.len()
    &&& forall|i: int| 0 <= i < lx.len() ==> #[trigger] cheads(evs, lx[i])
    &&& forall|i: int| 0 <= i < lx.len() ==> -1 <= (#[trigger] lp[i]).0 < i
    &&& forall|i: int|
        0 <= i < lx.len() && (#[trigger] lp[i]).0 < 0 ==> lp[i].1 == 0
    &&& forall|i: int|
        0 <= i < lx.len() && (#[trigger] lp[i]).0 >= 0 ==> 0 <= lp[i].1 && lp[i].1 + 1 < lx[lp[
            i].0].len() && lx[lp[i].0][lp[i].1] <= lx[i][0] && lx[i][lx[i].len() - 1] <= lx[lp[
            i].0][lp[i].1 + 1]
    &&& forall|i: int, i2: int|
        0 <= i < i2 < lx.len() && #[trigger] lp[i] == #[trigger] lp[i2] ==> lx[i][lx[i].len() - 1]
            <= lx[i2][0]
}

/// The contract run's resets of `p..p + n`.
pub open spec fn crs(rho: spec_fn(nat) -> bool, p: nat, n: nat) -> Seq<bool> {
    Seq::new(n, |k: int| rho((p + k) as nat))
}

/// The contract run's state at `e`, from `d` at `p`.
pub open spec fn cst(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat,
    e: nat, d: XDrv) -> XDrv {
    crun_st(chk, evs, p as int, crs(rho, p, (e - p) as nat), d, (e - p) as nat)
}

/// The contract run's verdict at event `q`, from `d` at `p`.
pub open spec fn ccode(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat,
    q: nat, d: XDrv) -> u8 {
    cnext_st(chk, cst(chk, evs, rho, p, q, d), evs[q as int], rho(q)).0
}

/// The contract run from `d` at `p` reports before `e`.
pub open spec fn crep(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat,
    e: nat, d: XDrv) -> bool {
    exists|q: nat| p <= q < e && #[trigger] ccode(chk, evs, rho, p, q, d) != WATCHED_OK
}

/// The head state at head `h` of loop execution `i`, from the snapshot `de`.
pub open spec fn chead_x(tr: Seq<XDrv>, lx: Seq<Seq<nat>>, rts: spec_fn(nat) -> (u8, u8, u8, u8),
    i: nat, h: int, de: XDrv) -> XDrv {
    let r = rts(i);
    chead_g(de, tr[lx[i as int][h] as int], de.tags.len(), r.0, r.1, r.2, r.3)
}

/// The path of the check from `d` at `p` in context `c`, before loop execution `i`, with the
/// heads `plan` picks, reports: some event's verdict is not `OK`, or a latch check fails. It is
/// a path of the check only if every head state on it is one the head can produce.
pub open spec fn cfrom(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8,
    plan: spec_fn(nat) -> int, c: CCtx, i: nat, p: nat, d: XDrv) -> bool
    decreases lx.len() - i,
{
    let e = cend_of(evs, lx, c);
    if i >= lx.len() {
        crep(chk, evs, rho, p, e, d) || (c.id >= 0 && !klatch(cst(chk, evs, rho, p, e, d).s,
            c.snap, rts(c.id as nat).0, rts(c.id as nat).1, rts(c.id as nat).2, rts(c.id as nat).3))
    } else if !cin(lp, i as int, c) {
        cfrom(evs, tr, lx, lp, rts, rho, chk, plan, c, (i + 1) as nat, p, d)
    } else {
        let b = lx[i as int][0];
        let de = cst(chk, evs, rho, p, b, d);
        let h = plan(i);
        let hh = chead_x(tr, lx, rts, i, h, de);
        crep(chk, evs, rho, p, b, d) || (0 <= h < lx[i as int].len() && khead_result(de.s, hh.s)
            && if h + 1 < lx[i as int].len() {
            cfrom(evs, tr, lx, lp, rts, rho, chk, plan, CCtx { id: i as int, it: h, snap: de.s },
                (i + 1) as nat, lx[i as int][h], hh)
        } else {
            cfrom(evs, tr, lx, lp, rts, rho, chk, plan, c, (i + 1) as nat, lx[i as int][h], hh)
        })
    }
}

/// Plans that agree from `i` on give the same paths.
pub proof fn lemma_cfrom_plan(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat) -> (u8, u8, u8, u8), rho: spec_fn(nat) -> bool,
    chk: spec_fn(nat) -> u8, plan: spec_fn(nat) -> int, plan2: spec_fn(nat) -> int, c: CCtx,
    i: nat, p: nat, d: XDrv)
    requires
        forall|x: nat| x >= i ==> #[trigger] plan(x) == plan2(x),
    ensures
        cfrom(evs, tr, lx, lp, rts, rho, chk, plan, c, i, p, d) == cfrom(evs, tr, lx, lp, rts,
            rho, chk, plan2, c, i, p, d),
    decreases lx.len() - i,
{
    if i < lx.len() {
        lemma_cfrom_plan(evs, tr, lx, lp, rts, rho, chk, plan, plan2, c, (i + 1) as nat, p, d);
        if cin(lp, i as int, c) {
            let b = lx[i as int][0];
            let de = cst(chk, evs, rho, p, b, d);
            let h = plan(i);
            assert(plan2(i) == h);
            if 0 <= h < lx[i as int].len() {
                let hh = chead_x(tr, lx, rts, i, h, de);
                lemma_cfrom_plan(evs, tr, lx, lp, rts, rho, chk, plan, plan2, CCtx {
                    id: i as int,
                    it: h,
                    snap: de.s,
                }, (i + 1) as nat, lx[i as int][h], hh);
                lemma_cfrom_plan(evs, tr, lx, lp, rts, rho, chk, plan, plan2, c, (i + 1) as nat,
                    lx[i as int][h], hh);
            }
        }
    }
}

// =============================================================================================
// The contract run as a trace
// =============================================================================================

/// The contract run's states and verdicts from `d` at `p`, as a trace.
pub open spec fn ctr_of(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, p: int, rs: Seq<bool>, d: XDrv)
    -> Seq<XDrv> {
    Seq::new((rs.len() + 1) as nat, |k: int| crun_st(chk, evs, p, rs, d, k as nat))
}

pub open spec fn ccodes_of(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, p: int, rs: Seq<bool>,
    d: XDrv) -> Seq<u8> {
    Seq::new(rs.len() as nat, |k: int| cnext_st(chk, crun_st(chk, evs, p, rs, d, k as nat),
        evs[p + k], rs[k]).0)
}

/// Without exposure slots, the contract run's states and verdicts are a trace.
pub proof fn lemma_crun_trace(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, p: int, rs: Seq<bool>,
    d: XDrv)
    requires
        d.s.expose_slots == 0,
        0 <= p,
        p + rs.len() <= evs.len(),
    ensures
        ctrace_at(chk, evs, p, rs, d, ctr_of(chk, evs, p, rs, d), ccodes_of(chk, evs, p, rs, d)),
{
    hide(cstep);
    let ctr = ctr_of(chk, evs, p, rs, d);
    let ccodes = ccodes_of(chk, evs, p, rs, d);
    assert forall|k: int| 0 <= k < rs.len() implies #[trigger] cstep(chk, ctr[k], evs[p + k],
        rs[k], ccodes[k], ctr[k + 1]) by {
        let dd = crun_st(chk, evs, p, rs, d, k as nat);
        lemma_crun_slots(chk, evs, p, rs, d, k as nat);
        lemma_cnext_st(chk, dd, evs[p + k], rs[k]);
        assert(ctr[k + 1] == crun_st(chk, evs, p, rs, d, (k + 1) as nat));
        assert(p + (k + 1) - 1 == p + k);
    }
}

/// The contract run's state after `k` events depends on the first `k` resets only.
pub proof fn lemma_crun_prefix(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, p: int, rs: Seq<bool>,
    rs2: Seq<bool>, d: XDrv, k: nat)
    requires
        k <= rs.len(),
        k <= rs2.len(),
        forall|q: int| 0 <= q < k ==> rs[q] == rs2[q],
    ensures
        crun_st(chk, evs, p, rs, d, k) == crun_st(chk, evs, p, rs2, d, k),
    decreases k,
{
    if k > 0 {
        lemma_crun_prefix(chk, evs, p, rs, rs2, d, (k - 1) as nat);
    }
}

/// The resets of a segment, as a prefix of a longer one.
pub proof fn lemma_crs_prefix(rho: spec_fn(nat) -> bool, p: nat, n: nat, n2: nat)
    requires
        n <= n2,
    ensures
        forall|q: int| 0 <= q < n ==> #[trigger] crs(rho, p, n)[q] == crs(rho, p, n2)[q],
{
}

/// The verdict at `q` and the state at `q`, from the trace of the segment `p..e`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cst_trace(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    p: nat, e: nat, q: nat, d: XDrv)
    requires
        p <= q <= e,
    ensures
        cst(chk, evs, rho, p, q, d) == ctr_of(chk, evs, p as int, crs(rho, p, (e - p) as nat), d)[
            q - p],
        q < e ==> ccode(chk, evs, rho, p, q, d) == ccodes_of(chk, evs, p as int, crs(rho, p, (e
            - p) as nat), d)[q - p],
{
    hide(crun_st);
    hide(cnext_st);
    let rse = crs(rho, p, (e - p) as nat);
    let rsq = crs(rho, p, (q - p) as nat);
    lemma_crs_prefix(rho, p, (q - p) as nat, (e - p) as nat);
    lemma_crun_prefix(chk, evs, p as int, rsq, rse, d, (q - p) as nat);
    if q < e {
        assert(rse[q - p] == rho(q));
    }
}

// =============================================================================================
// The start
// =============================================================================================

/// The code's start is related to itself and keeps `ckhc`.
pub proof fn lemma_crel_start(d0: XDrv)
    requires
        xinit(d0),
        d0.s.expose_slots == 0,
    ensures
        crel(tree_init(), d0, d0),
        ckhc(d0),
{
    let a = tree_init();
    assert(a.count == 1);
    assert forall|q: nat, u: nat|
        q < a.count && clive(d0, q) && #[trigger] a.nodes[q].ancestors.contains(u) implies clive(
        d0, u) by {
        assert(q == 0);
        assert(a.nodes[0] == root_node());
        assert(root_node().ancestors.contains(u) ==> u == 0);
    }
    assert(kslot(d0.s, 0) == slot_empty_fn() && kslot(d0.s, 1) == slot_empty_fn());
    assert(d0.s.cell == 0u8);
    assert(0u8 & 3u8 == 0u8) by (bit_vector);
    assert(crel_slot(d0, d0, 0) && crel_slot(d0, d0, 1));
    assert forall|j: int| 2 <= j < 6 implies !(#[trigger] kslot(d0.s, j)).chosen && !kslot(d0.s,
        j).chosen by {}
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(d0.s, j).chosen implies khc(kslot(d0.s,
        j)) by {}
}

// =============================================================================================
// The setting and the segments
// =============================================================================================

/// The setting of the theorem's paths: the instance that reports at `m` (theorem 20), and the
/// run's loop executions, each with L2 and L4.
pub open spec fn cset(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>) -> bool {
    &&& xreport(ch, evs, tr, codes, m, d0)
    &&& d0.s.expose_slots == 0
    &&& no_int(evs)
    &&& a5_frames(evs)
    &&& tree_ok(evs.take(m as int))
    &&& lx_ok(evs, lx, lp)
    &&& forall|i: int| 0 <= i < lx.len() ==> #[trigger] cloop(evs, lx[i])
}

/// The instance's run, on the events up to its report.
pub proof fn lemma_cset_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, l: nat)
    requires
        cset(ch, evs, tr, codes, m, d0, lx, lp),
        l <= m,
    ensures
        ({
            let e1 = evs.take(m as int + 1);
            &&& xtrace(ch, e1, tr, codes)
            &&& no_int(e1)
            &&& a5_frames(e1)
            &&& tree_ok(e1.take(l as int))
            &&& tree_ok(e1.take(m as int))
            &&& e1.take(l as int) == evs.take(l as int)
            &&& e1.take(m as int) == evs.take(m as int)
            &&& e1.len() == m + 1
            &&& tr[0].s.expose_slots == 0
            &&& forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK
        }),
{
    let e1 = evs.take(m as int + 1);
    lemma_a5_prefix(evs, (m + 1) as nat);
    assert(no_int(e1)) by {
        assert forall|i: int| 0 <= i < e1.len() implies #[trigger] no_int_ev(e1[i]) by {
            assert(e1[i] == evs[i]);
        }
    }
    assert(e1.take(l as int) =~= evs.take(l as int));
    assert(e1.take(m as int) =~= evs.take(m as int));
    lemma_tree_take_ok(evs, l as int, m as int);
}

/// The trace of the segment `p..e` of a path, on the instance's events.
pub proof fn lemma_cseg_trace(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    m: nat, p: nat, e: nat, d: XDrv)
    requires
        p <= e <= m + 1,
        m < evs.len(),
        d.s.expose_slots == 0,
    ensures
        ({
            let rs = crs(rho, p, (e - p) as nat);
            let ctr = ctr_of(chk, evs, p as int, rs, d);
            let ccodes = ccodes_of(chk, evs, p as int, rs, d);
            &&& ctrace_at(chk, evs.take(m as int + 1), p as int, rs, d, ctr, ccodes)
            &&& cst(chk, evs, rho, p, e, d) == ctr[e - p]
            &&& forall|q: nat| p <= q < e ==> #[trigger] ccode(chk, evs, rho, p, q, d) == ccodes[q
                - p]
        }),
{
    let rs = crs(rho, p, (e - p) as nat);
    let ctr = ctr_of(chk, evs, p as int, rs, d);
    let ccodes = ccodes_of(chk, evs, p as int, rs, d);
    lemma_crun_trace(chk, evs, p as int, rs, d);
    lemma_ctrace_take(chk, evs, p as int, rs, d, ctr, ccodes, m as int + 1);
    lemma_cst_trace(chk, evs, rho, p, e, e, d);
    assert forall|q: nat| p <= q < e implies #[trigger] ccode(chk, evs, rho, p, q, d)
        == ccodes[q - p] by {
        lemma_cst_trace(chk, evs, rho, p, e, q, d);
    }
}

/// A segment `p..e` of a path that reports `OK` throughout stays related to the instance, keeps
/// `ckhc`, and keeps the codes of the tags it had.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cseg_x(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, rho: spec_fn(nat) -> bool,
    chk: spec_fn(nat) -> u8, p: nat, e: nat, d: XDrv)
    requires
        cset(ch, evs, tr, codes, m, d0, lx, lp),
        p <= e <= m,
        crel(tree_run(evs.take(p as int))->Ok_0, tr[p as int], d),
        ckhc(d),
        cagree(ch, chk, evs.take(m as int + 1), tr, p as int, e as int),
        forall|q: nat| p <= q < e ==> #[trigger] ccode(chk, evs, rho, p, q, d) == WATCHED_OK,
    ensures
        ({
            let de = cst(chk, evs, rho, p, e, d);
            &&& crel(tree_run(evs.take(e as int))->Ok_0, tr[e as int], de)
            &&& ckhc(de)
            &&& d.tags.len() <= de.tags.len()
            &&& forall|q: int| 0 <= q < d.tags.len() ==> #[trigger] de.tags[q] == d.tags[q]
        }),
{
    hide(crel);
    hide(ckhc);
    hide(ctrace_at);
    hide(cagree);
    hide(cst);
    hide(ccode);
    let e1 = evs.take(m as int + 1);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, e);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, p);
    assert(d.s.expose_slots == 0) by {
        reveal(crel);
    }
    lemma_cseg_trace(chk, evs, rho, m, p, e, d);
    let rs = crs(rho, p, (e - p) as nat);
    let ctr = ctr_of(chk, evs, p as int, rs, d);
    let ccodes = ccodes_of(chk, evs, p as int, rs, d);
    assert forall|q: int| 0 <= q < e - p implies #[trigger] ccodes[q] == WATCHED_OK by {
        assert(ccode(chk, evs, rho, p, (p + q) as nat, d) == ccodes[(p + q) - p]);
    }
    assert(e1.take(p as int) == evs.take(p as int));
    lemma_cseg(ch, chk, e1, tr, codes, p, rs, d, ctr, ccodes, e);
    lemma_ckhc_seg(ch, chk, e1, tr, codes, p, rs, d, ctr, ccodes, e);
}

/// A path that reaches the instance's report at `m` related to it reports at `m` or before.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_creport_x(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, p: nat, d: XDrv)
    requires
        cset(ch, evs, tr, codes, m, d0, lx, lp),
        p <= m,
        crel(tree_run(evs.take(p as int))->Ok_0, tr[p as int], d),
        cagree(ch, chk, evs.take(m as int + 1), tr, p as int, m as int),
    ensures
        crep(chk, evs, rho, p, m + 1, d),
{
    hide(crel);
    hide(ctrace_at);
    hide(cagree);
    hide(cst);
    hide(ccode);
    let e1 = evs.take(m as int + 1);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, p);
    assert(d.s.expose_slots == 0) by {
        reveal(crel);
    }
    lemma_cseg_trace(chk, evs, rho, m, p, m + 1, d);
    let rs = crs(rho, p, (m + 1 - p) as nat);
    let ctr = ctr_of(chk, evs, p as int, rs, d);
    let ccodes = ccodes_of(chk, evs, p as int, rs, d);
    lemma_cseg_report2(ch, chk, e1, tr, codes, p, rs, d, ctr, ccodes, m);
    let q = choose|q: int| 0 <= q <= m - p && #[trigger] ccodes[q] != WATCHED_OK;
    assert(ccode(chk, evs, rho, p, (p + q) as nat, d) == ccodes[(p + q) - p]);
    assert(ccode(chk, evs, rho, p, (p + q) as nat, d) != WATCHED_OK);
}

// =============================================================================================
// The heads of a loop execution
// =============================================================================================

/// The latch check of a slot against a snapshot slot that stands for it passes.
pub proof fn lemma_klatch_slot_ksim(x: WatchedSlot, e: WatchedSlot, common: bool, writers: bool,
    may: bool, init_ok: bool)
    requires
        ksim(x, e),
    ensures
        klatch_slot(x, e, common, writers, may, init_ok),
{
}

/// At a loop's entry, the latch check of the unrolled run's state against the check's related
/// snapshot passes.
pub proof fn lemma_klatch_rel_refl(a: AbsState, dc: XDrv, dk: XDrv, common: u8, writers: u8,
    may: u8, inits: u8)
    requires
        crel(a, dc, dk),
    ensures
        klatch(dc.s, dk.s, common, writers, may, inits),
{
    hide(ksim);
    hide(klatch_slot);
    lemma_crel_get(a, dc, dk, 0);
    assert(crel_slot(dc, dk, 0) && crel_slot(dc, dk, 1));
    assert forall|j: int| 0 <= j < 6 implies klatch_slot(#[trigger] kslot(dc.s, j), kslot(dk.s, j),
        common & kbit(j) != 0, writers & kbit(j) != 0, may & kbit(j) != 0, inits & kbit(j) != 0) by {
        if kslot(dk.s, j).chosen {
            if j >= 2 {
                assert(!kslot(dk.s, j).chosen);
            }
            assert(crel_slot(dc, dk, j));
            lemma_klatch_slot_ksim(kslot(dc.s, j), kslot(dk.s, j), common & kbit(j) != 0, writers
                & kbit(j) != 0, may & kbit(j) != 0, inits & kbit(j) != 0);
        } else {
            reveal(klatch_slot);
        }
    }
    assert(klatch_slot(dc.s.w, dk.s.w, common & 1 != 0, writers & 1 != 0, may & 1 != 0, inits & 1 != 0)) by {
        assert(kslot(dc.s, 0) == dc.s.w && kbit(0) == 1u8);
    }
    assert(klatch_slot(dc.s.t, dk.s.t, common & 2 != 0, writers & 2 != 0, may & 2 != 0, inits & 2 != 0)) by {
        assert(kslot(dc.s, 1) == dc.s.t && kbit(1) == 2u8);
    }
    assert(klatch_slot(dc.s.e1, dk.s.e1, common & 4 != 0, writers & 4 != 0, may & 4 != 0, inits & 4 != 0)) by {
        assert(kslot(dc.s, 2) == dc.s.e1 && kbit(2) == 4u8);
    }
    assert(klatch_slot(dc.s.e2, dk.s.e2, common & 8 != 0, writers & 8 != 0, may & 8 != 0, inits & 8 != 0)) by {
        assert(kslot(dc.s, 3) == dc.s.e2 && kbit(3) == 8u8);
    }
    assert(klatch_slot(dc.s.e3, dk.s.e3, common & 16 != 0, writers & 16 != 0, may & 16 != 0, inits & 16 != 0)) by {
        assert(kslot(dc.s, 4) == dc.s.e3 && kbit(4) == 16u8);
    }
    assert(klatch_slot(dc.s.e4, dk.s.e4, common & 32 != 0, writers & 32 != 0, may & 32 != 0, inits & 32 != 0)) by {
        assert(kslot(dc.s, 5) == dc.s.e4 && kbit(5) == 32u8);
    }
}

/// At a loop's entry, no slot dead there has come back.
pub proof fn lemma_cnorevive_refl(a: AbsState, tr: Seq<XDrv>, de: XDrv, b: nat)
    requires
        crel(a, tr[b as int], de),
    ensures
        cnorevive(tr, de, b, b),
{
    hide(ksim);
    lemma_crel_get(a, tr[b as int], de, 0);
    assert forall|j: int|
        0 <= j < 2 && #[trigger] kslot(tr[b as int].s, j).chosen && !kslot(de.s, j).chosen implies !kslot(
        tr[b as int].s, j).protected || !kslot(tr[b as int].s, j).initialized by {
        assert(crel_slot(tr[b as int], de, j));
    }
}

/// A filled `W` or `T` of a run has its tag's protector and initialization (theorem 16), and its
/// tag is not a `Cell`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_slot_pi(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    l: nat, j: int)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        no_int(evs),
        l <= evs.len(),
        tree_ok(evs.take(l as int)),
        forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK,
        0 <= j < 2,
        kslot(tr[l as int].s, j).chosen,
    ensures
        ({
            let a = tree_run(evs.take(l as int))->Ok_0;
            let h = tr[l as int].hold[j];
            let x = kslot(tr[l as int].s, j);
            &&& h < a.count
            &&& !a.nodes[h].cell
            &&& x.protected == a.nodes[h].protected
            &&& x.initialized == a.nodes[h].initialized
        }),
{
    hide(cctx);
    let a = tree_run(evs.take(l as int))->Ok_0;
    let d = tr[l as int];
    let x = kslot(d.s, j);
    let h = d.hold[j];
    lemma_cctx_run(ch, evs, tr, codes, l);
    lemma_cctx_get(a, d);
    let pend = theorem_kperm(ch, evs, tr, codes, l);
    lemma_xprel_get(a, d, pend);
    assert(xperm_j(a, d, pend, j));
    lemma_xstr_get(a, d);
    assert(xslot_ok(a, d, j));
    lemma_xwt_nocell(a, d);
    assert(d.s.cell & kbit(j) == 0u8) by {
        assert(kbit(0) == 1u8 && kbit(1) == 2u8);
    }
    assert(a.nodes[h].main);
    assert(xsr(x, of_node(a.nodes[h]), x.tree == 0, pend & kbit(j) != 0u8));
}

// =============================================================================================
// The goals
// =============================================================================================

/// Every tag of a run without pointers created from integers is in the allocation's tree.
pub proof fn lemma_all_main_run(evs: Seq<TEv>, k: int)
    requires
        no_int(evs),
        0 <= k <= evs.len(),
        tree_ok(evs.take(k)),
    ensures
        all_main(tree_run(evs.take(k))->Ok_0),
    decreases k,
{
    if k == 0 {
        assert(evs.take(0) =~= Seq::<TEv>::empty());
        let a = tree_init();
        assert(a.nodes[0] == root_node());
    } else {
        let cur = evs.take(k);
        assert(cur.drop_last() =~= evs.take(k - 1));
        assert(cur.last() == evs[k - 1]);
        lemma_tree_prefix(cur);
        lemma_all_main_run(evs, k - 1);
        lemma_ti_run(evs.take(k - 1));
        assert(no_int_ev(evs[k - 1]));
        lemma_step_main(tree_run(evs.take(k - 1))->Ok_0, evs[k - 1]);
    }
}

/// An access through a tag of the allocation's tree keeps initialization.
pub proof fn lemma_access_init_kept(a: AbsState, e: nat, wr: bool, t: nat)
    requires
        ti(a),
        all_main(a),
        tree_access(a, TPtr::Tag(e), wr) is Ok,
        t < a.count,
        a.nodes[t].initialized,
    ensures
        tree_access(a, TPtr::Tag(e), wr)->Ok_0.nodes[t].initialized,
{
    let x = eff(a, e);
    if a.nodes[e].cell {
        assert(cell_ok(a, e)) by {
            reveal(ti);
        }
    }
    let l = local_set(a, x);
    let f = foreign_set(a, x);
    lemma_tapply(a, l, f, wr);
    assert(a.nodes[x].main);
    let b = tapply(a, l, f, wr)->Some_0;
    assert(b.nodes[t] == apply_step(a, l, f, t, wr)->Some_0);
}

/// Initialization is never undone (without pointers created from integers).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_init_step(a: AbsState, ev: TEv, t: nat)
    requires
        ti(a),
        all_main(a),
        no_int_ev(ev),
        tree_step(a, ev) is Ok,
        t < a.count,
        a.nodes[t].initialized,
    ensures
        tree_step(a, ev)->Ok_0.nodes[t].initialized,
{
    hide(tree_access);
    let b = tree_step(a, ev)->Ok_0;
    match ev {
        TEv::Retag(p, g) => {
            let rd = g.covers && !new_is_cell(g);
            let c = if rd {
                tree_access(a, p, false)->Ok_0
            } else {
                a
            };
            if rd {
                match p {
                    TPtr::Tag(e) => lemma_access_init_kept(a, e, false, t),
                    _ => {
                        reveal(tree_access);
                    },
                }
            }
            lemma_cread_tree(a, c, p, g);
            match p {
                TPtr::Tag(q) => {
                    if q < c.count {
                        lemma_add_node_ti_shape(c, Some(q), g);
                    }
                },
                TPtr::Int => {},
                TPtr::Unknown => {},
            }
        },
        TEv::Access(p, wr) => {
            match p {
                TPtr::Tag(e) => lemma_access_init_kept(a, e, wr, t),
                _ => {
                    reveal(tree_access);
                },
            }
        },
        TEv::Dealloc(p) => {
            assert(tree_access(a, p, true) is Ok);
            match p {
                TPtr::Tag(e) => lemma_access_init_kept(a, e, true, t),
                _ => {
                    reveal(tree_access);
                },
            }
        },
        TEv::EndProt(q) => {
            if q < a.count && end_cond(a.nodes[q]) {
                let l = local_set(a, q);
                let f = end_foreign(a, q);
                let k = a.nodes[q].perm == Perm::Active;
                lemma_tapply(a, l, f, k);
                assert(a.nodes[q].main);
                let c = tapply(a, l, f, k)->Some_0;
                assert(b == set_node(c, q, unprotect(c.nodes[q])));
                assert(c.nodes[t] == apply_step(a, l, f, t, k)->Some_0);
            } else if q < a.count {
                assert(b == set_node(a, q, unprotect(a.nodes[q])));
            }
        },
        TEv::Expose(p) => {
            match p {
                TPtr::Tag(e) => {
                    if e < a.count {
                        assert(b == set_node(a, e, Node { exposed: true, ..a.nodes[e] }));
                    }
                },
                _ => {},
            }
        },
    }
}

/// Initialization is never undone along a run without pointers created from integers.
pub proof fn lemma_init_run(evs: Seq<TEv>, j: int, k: int, t: nat)
    requires
        no_int(evs),
        0 <= j <= k <= evs.len(),
        tree_ok(evs.take(k)),
        t < tree_run(evs.take(j))->Ok_0.count,
        tree_run(evs.take(j))->Ok_0.nodes[t].initialized,
    ensures
        t < tree_run(evs.take(k))->Ok_0.count,
        tree_run(evs.take(k))->Ok_0.nodes[t].initialized,
    decreases k - j,
{
    if k > j {
        let cur = evs.take(k);
        assert(cur.drop_last() =~= evs.take(k - 1));
        assert(cur.last() == evs[k - 1]);
        lemma_tree_prefix(cur);
        lemma_init_run(evs, j, k - 1, t);
        lemma_ti_run(evs.take(k - 1));
        lemma_all_main_run(evs, k - 1);
        lemma_count_grows(evs, k - 1, k);
        assert(no_int_ev(evs[k - 1]));
        lemma_init_step(tree_run(evs.take(k - 1))->Ok_0, evs[k - 1], t);
    }
}

/// `cagree` on a part of a range.
pub proof fn lemma_cagree_sub(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, evs: Seq<TEv>,
    tr: Seq<XDrv>, l: int, k: int, l2: int, k2: int)
    requires
        cagree(ch, chk, evs, tr, l, k),
        l <= l2,
        k2 <= k,
    ensures
        cagree(ch, chk, evs, tr, l2, k2),
{
}

/// A path that reaches the first initialization of a tag it does not know, related to the
/// instance, reports there or before.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_crevive_x(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, p: nat, d: XDrv, t: nat, pos: nat)
    requires
        cset(ch, evs, tr, codes, m, d0, lx, lp),
        p <= pos < m,
        crel(tree_run(evs.take(p as int))->Ok_0, tr[p as int], d),
        cagree(ch, chk, evs.take(m as int + 1), tr, p as int, pos as int + 1),
        t < d.tags.len(),
        d.tags[t as int] == WATCHED_UNKNOWN_TAG,
        t < tree_run(evs.take(p as int))->Ok_0.count,
        !tree_run(evs.take(p as int))->Ok_0.nodes[t].cell,
        !tree_run(evs.take(p as int))->Ok_0.nodes[t].initialized,
        tree_run(evs.take(pos as int + 1))->Ok_0.nodes[t].initialized,
    ensures
        crep(chk, evs, rho, p, pos + 1, d),
{
    hide(crel);
    hide(ctrace_at);
    hide(cagree);
    hide(cst);
    hide(ccode);
    let e1 = evs.take(m as int + 1);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, p);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, pos);
    assert(d.s.expose_slots == 0) by {
        reveal(crel);
    }
    lemma_cseg_trace(chk, evs, rho, m, p, pos + 1, d);
    let rs = crs(rho, p, (pos + 1 - p) as nat);
    let ctr = ctr_of(chk, evs, p as int, rs, d);
    let ccodes = ccodes_of(chk, evs, p as int, rs, d);
    assert(e1.take(pos as int + 1) =~= evs.take(pos as int + 1));
    assert(tree_ok(e1.take(pos as int + 1))) by {
        lemma_tree_take_ok(evs, pos as int + 1, m as int);
    }
    lemma_crevive_seg(ch, chk, e1, tr, codes, p, rs, d, ctr, ccodes, pos + 1, t);
    let q = choose|q: int| 0 <= q < pos + 1 - p && #[trigger] ccodes[q] != WATCHED_OK;
    assert(ccode(chk, evs, rho, p, (p + q) as nat, d) == ccodes[(p + q) - p]);
}

/// A path that reaches the latch of its iteration related to the instance, whose latch check
/// against the snapshot fails, reports or fails its own latch check.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_clatch_x(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, p: nat, d: XDrv, e: nat, snap: KState,
    common: u8, writers: u8, may: u8, inits: u8)
    requires
        cset(ch, evs, tr, codes, m, d0, lx, lp),
        p <= e <= m,
        crel(tree_run(evs.take(p as int))->Ok_0, tr[p as int], d),
        ckhc(d),
        cagree(ch, chk, evs.take(m as int + 1), tr, p as int, e as int),
        !klatch(tr[e as int].s, snap, common, writers, may, inits),
        forall|j: int|
            0 <= j < 6 && #[trigger] kslot(snap, j).chosen ==> j < 2 && kslot(tr[p as int].s,
                j).chosen && clive(d, tr[p as int].hold[j]),
    ensures
        crep(chk, evs, rho, p, e, d) || !klatch(cst(chk, evs, rho, p, e, d).s, snap, common,
            writers, may, inits),
{
    hide(crel);
    hide(cagree);
    hide(cst);
    hide(ccode);
    hide(klatch);
    if !crep(chk, evs, rho, p, e, d) {
        assert forall|q: nat| p <= q < e implies #[trigger] ccode(chk, evs, rho, p, q, d)
            == WATCHED_OK by {}
        lemma_cseg_x(ch, evs, tr, codes, m, d0, lx, lp, rho, chk, p, e, d);
        let de = cst(chk, evs, rho, p, e, d);
        let e1 = evs.take(m as int + 1);
        lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, e);
        assert forall|j: int|
            0 <= j < 6 && #[trigger] kslot(snap, j).chosen implies j < 2 && kslot(tr[e as int].s,
            j).chosen && clive(de, tr[e as int].hold[j]) by {
            lemma_xhold_run(ch, e1, tr, codes, p, e, j);
            let h = tr[p as int].hold[j];
            assert(clive(d, h));
            assert(de.tags[h as int] == d.tags[h as int]);
        }
        assert(e1.take(e as int) == evs.take(e as int));
        if klatch(de.s, snap, common, writers, may, inits) {
            lemma_clatch(tree_run(evs.take(e as int))->Ok_0, tr[e as int], de, snap, common,
                writers, may, inits);
        }
    }
}

// =============================================================================================
// The case analysis
// =============================================================================================

/// What a path must reach: the instance's report at `m` (kind 0); the latch at its context's
/// end (kind 1); the first initialization of tag `t`, which it does not know, at event `pos`
/// (kind 2).
pub struct CGoal {
    pub kind: u8,
    pub pos: nat,
    pub t: nat,
}

/// The path from `d` at `p` in context `c`, before loop execution `i`, is related to the
/// instance and can reach its goal.
pub open spec fn cinv(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, rts: spec_fn(nat) -> (u8, u8, u8, u8),
    chk: spec_fn(nat) -> u8, c: CCtx, i: nat, p: nat, d: XDrv, g: CGoal) -> bool {
    let e = cend_of(evs, lx, c);
    let a = tree_run(evs.take(p as int))->Ok_0;
    &&& cset(ch, evs, tr, codes, m, d0, lx, lp)
    &&& cagree(ch, chk, evs.take(m as int + 1), tr, 0, m as int)
    &&& p <= g.pos <= m
    &&& p <= e
    &&& (g.kind == 1u8 ==> g.pos == e)
    &&& (g.kind != 1u8 ==> g.pos < e)
    &&& g.kind <= 2u8
    &&& crel(a, tr[p as int], d)
    &&& ckhc(d)
    &&& (c.id < 0 ==> c.it == 0)
    &&& (c.id >= 0 ==> c.id < i && c.id < lx.len() && 0 <= c.it && c.it + 1 < lx[c.id].len()
        && lx[c.id][c.it] <= p)
    &&& forall|i2: int| i <= i2 < lx.len() && #[trigger] cin(lp, i2, c) ==> p <= lx[i2][0]
    &&& (g.kind == 0u8 ==> g.pos == m)
    &&& (g.kind == 1u8 ==> c.id >= 0 && !klatch(tr[g.pos as int].s, c.snap, rts(c.id as nat).0,
        rts(c.id as nat).1, rts(c.id as nat).2, rts(c.id as nat).3) && forall|j: int|
        0 <= j < 6 && #[trigger] kslot(c.snap, j).chosen ==> j < 2 && kslot(tr[p as int].s,
            j).chosen && clive(d, tr[p as int].hold[j]))
    &&& (g.kind == 2u8 ==> g.pos < m && g.t < d.tags.len() && d.tags[g.t as int]
        == WATCHED_UNKNOWN_TAG && g.t < a.count && !a.nodes[g.t].cell && !tree_run(evs.take(
        g.pos as int))->Ok_0.nodes[g.t].initialized && tree_run(evs.take(g.pos as int + 1))->Ok_0.nodes[g.t].initialized)
}

/// At the end of its context (no loop left before it), a path reaches its goal.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cgoal_end(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8,
    c: CCtx, i: nat, p: nat, d: XDrv, g: CGoal)
    requires
        cinv(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g),
    ensures
        crep(chk, evs, rho, p, g.pos + 1, d) || (g.kind == 1u8 && !klatch(cst(chk, evs, rho, p,
            g.pos, d).s, c.snap, rts(c.id as nat).0, rts(c.id as nat).1, rts(c.id as nat).2, rts(c.id as nat).3)),
        g.kind == 1u8 ==> crep(chk, evs, rho, p, g.pos, d) || !klatch(cst(chk, evs, rho, p,
            g.pos, d).s, c.snap, rts(c.id as nat).0, rts(c.id as nat).1, rts(c.id as nat).2, rts(c.id as nat).3),
{
    hide(crel);
    hide(cagree);
    hide(cst);
    hide(ccode);
    hide(klatch);
    hide(cset);
    let e1 = evs.take(m as int + 1);
    if g.kind == 0u8 {
        lemma_cagree_sub(ch, chk, e1, tr, 0, m as int, p as int, m as int);
        lemma_creport_x(ch, evs, tr, codes, m, d0, lx, lp, rho, chk, p, d);
    } else if g.kind == 2u8 {
        assert(m < evs.len()) by {
            reveal(cset);
        }
        lemma_cagree_sub(ch, chk, e1, tr, 0, m as int, p as int, g.pos as int + 1);
        let a = tree_run(evs.take(p as int))->Ok_0;
        assert(tree_ok(evs.take(g.pos as int + 1))) by {
            reveal(cset);
            lemma_tree_take_ok(evs, g.pos as int + 1, m as int);
        }
        if a.nodes[g.t].initialized {
            assert(no_int(evs)) by {
                reveal(cset);
            }
            lemma_tree_take_ok(evs, g.pos as int, g.pos as int + 1);
            lemma_init_run(evs, p as int, g.pos as int, g.t);
        }
        lemma_crevive_x(ch, evs, tr, codes, m, d0, lx, lp, rho, chk, p, d, g.t, g.pos);
    } else {
        lemma_cagree_sub(ch, chk, e1, tr, 0, m as int, p as int, g.pos as int);
        let r = rts(c.id as nat);
        lemma_clatch_x(ch, evs, tr, codes, m, d0, lx, lp, rho, chk, p, d, g.pos, c.snap, r.0,
            r.1, r.2, r.3);
        if crep(chk, evs, rho, p, g.pos, d) {
            let q = choose|q: nat| p <= q < g.pos && #[trigger] ccode(chk, evs, rho, p, q, d)
                != WATCHED_OK;
            assert(p <= q < g.pos + 1);
        }
    }
}

/// The head's conditions at head `hh` of a loop execution with heads `ls`, entry `b` and the
/// check's snapshot `de`: the latch check of the instance against the snapshot passes, and no
/// slot dead at the entry has come back.
pub open spec fn cgood(tr: Seq<XDrv>, ls: Seq<nat>, de: XDrv, b: nat, r: (u8, u8, u8, u8), hh: int)
    -> bool {
    klatch(tr[ls[hh] as int].s, de.s, r.0, r.1, r.2, r.3) && cnorevive(tr, de, b, ls[hh])
}

/// The first head among `h..=ht` where the head's conditions fail, if any.
pub proof fn lemma_cbad(tr: Seq<XDrv>, ls: Seq<nat>, de: XDrv, b: nat, r: (u8, u8, u8, u8), ht: int,
    h: int) -> (f: Option<int>)
    requires
        1 <= h <= ht + 1,
        ht < ls.len(),
        forall|hh: int| 1 <= hh < h ==> #[trigger] cgood(tr, ls, de, b, r, hh),
    ensures
        f is None ==> forall|hh: int| 1 <= hh <= ht ==> #[trigger] cgood(tr, ls, de, b, r, hh),
        f is Some ==> 1 <= f->Some_0 <= ht && !cgood(tr, ls, de, b, r, f->Some_0) && forall|hh: int|
            1 <= hh < f->Some_0 ==> #[trigger] cgood(tr, ls, de, b, r, hh),
    decreases ht + 1 - h,
{
    if h > ht {
        None
    } else if !cgood(tr, ls, de, b, r, h) {
        Some(h)
    } else {
        lemma_cbad(tr, ls, de, b, r, ht, h + 1)
    }
}

/// The facts at a loop execution's entry, on a path that reached it related to the instance.
pub open spec fn cloopf(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, rts: spec_fn(nat) -> (u8, u8, u8, u8),
    chk: spec_fn(nat) -> u8, c: CCtx, i: nat, p: nat, d: XDrv, g: CGoal, de: XDrv) -> bool {
    let b = lx[i as int][0];
    &&& cinv(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g)
    &&& i < lx.len()
    &&& cin(lp, i as int, c)
    &&& p <= b <= g.pos
    &&& crel(tree_run(evs.take(b as int))->Ok_0, tr[b as int], de)
    &&& ckhc(de)
    &&& d.tags.len() <= de.tags.len()
    &&& forall|q: int| 0 <= q < d.tags.len() ==> #[trigger] de.tags[q] == d.tags[q]
}

/// The head state at a head whose conditions hold passes the head's check and is related to the
/// instance.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cloop_head(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), chk: spec_fn(nat) -> u8, c: CCtx, i: nat, p: nat, d: XDrv,
    g: CGoal, de: XDrv, h: int)
    requires
        cloopf(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g, de),
        0 <= h < lx[i as int].len(),
        lx[i as int][h] <= g.pos,
        h == 0 || cgood(tr, lx[i as int], de, lx[i as int][0], rts(i), h),
    ensures
        ({
            let l = lx[i as int][h];
            let hh = chead_x(tr, lx, rts, i, h, de);
            &&& khead_result(de.s, hh.s)
            &&& crel(tree_run(evs.take(l as int))->Ok_0, tr[l as int], hh)
            &&& ckhc(hh)
            &&& hh.tags.len() == tr[l as int].tags.len()
            &&& de.tags.len() <= hh.tags.len()
            &&& forall|q: int| 0 <= q < de.tags.len() ==> #[trigger] hh.tags[q] == de.tags[q]
        }),
{
    hide(crel);
    hide(ckhc);
    hide(cinv);
    hide(khead_result);
    hide(klatch);
    hide(cnorevive);
    hide(chead_g);
    let ls = lx[i as int];
    let b = ls[0];
    let l = ls[h];
    let r = rts(i);
    let e1 = evs.take(m as int + 1);
    assert(cset(ch, evs, tr, codes, m, d0, lx, lp) && g.pos <= m) by {
        reveal(cinv);
    }
    assert(cheads(evs, ls) && cloop(evs, ls)) by {
        reveal(cinv);
    }
    assert(b <= l) by {
        if h > 0 {
            assert(ls[0] < ls[h]);
        }
    }
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, l);
    lemma_cloop_take(evs, ls, (m + 1) as nat, h);
    assert(e1.take(b as int) =~= evs.take(b as int));
    assert(e1.take(l as int) =~= evs.take(l as int));
    if h == 0 {
        lemma_klatch_rel_refl(tree_run(evs.take(b as int))->Ok_0, tr[b as int], de, r.0, r.1,
            r.2, r.3);
        lemma_cnorevive_refl(tree_run(evs.take(b as int))->Ok_0, tr, de, b);
    }
    assert(de.tags.len() == tr[b as int].tags.len()) by {
        reveal(crel);
    }
    lemma_chead_rel(ch, e1, tr, codes, b, l, de, r.0, r.1, r.2, r.3);
    lemma_xhold_run(ch, e1, tr, codes, b, l, 0);
    reveal(chead_g);
}

/// The goal's facts carried from `p` (state `d`) to a later head `l` (state `hh`) that keeps
/// the codes of `d`'s tags: the snapshot slots of a latch goal stay filled with known tags; the
/// tag of a revival goal stays unknown, not a `Cell`, and existing.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cgoal_carry(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, snap: KState,
    p: nat, d: XDrv, l: nat, hh: XDrv, g: CGoal)
    requires
        cset(ch, evs, tr, codes, m, d0, lx, lp),
        p <= l <= m,
        d.tags.len() <= hh.tags.len(),
        forall|q: int| 0 <= q < d.tags.len() ==> #[trigger] hh.tags[q] == d.tags[q],
        g.kind == 1u8 ==> forall|j: int|
            0 <= j < 6 && #[trigger] kslot(snap, j).chosen ==> j < 2 && kslot(tr[p as int].s,
                j).chosen && clive(d, tr[p as int].hold[j]),
        g.kind == 2u8 ==> g.t < d.tags.len() && d.tags[g.t as int] == WATCHED_UNKNOWN_TAG && g.t
            < tree_run(evs.take(p as int))->Ok_0.count && !tree_run(evs.take(
            p as int))->Ok_0.nodes[g.t].cell,
    ensures
        g.kind == 1u8 ==> forall|j: int|
            0 <= j < 6 && #[trigger] kslot(snap, j).chosen ==> j < 2 && kslot(tr[l as int].s,
                j).chosen && clive(hh, tr[l as int].hold[j]),
        g.kind == 2u8 ==> g.t < hh.tags.len() && hh.tags[g.t as int] == WATCHED_UNKNOWN_TAG && g.t
            < tree_run(evs.take(l as int))->Ok_0.count && !tree_run(evs.take(
            l as int))->Ok_0.nodes[g.t].cell,
{
    hide(cset);
    let e1 = evs.take(m as int + 1);
    assert(m < evs.len()) by {
        reveal(cset);
    }
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, l);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, p);
    assert(tree_ok(evs.take(l as int))) by {
        reveal(cset);
        lemma_tree_take_ok(evs, l as int, m as int);
    }
    if g.kind == 1u8 {
        assert forall|j: int|
            0 <= j < 6 && #[trigger] kslot(snap, j).chosen implies j < 2 && kslot(tr[l as int].s,
            j).chosen && clive(hh, tr[l as int].hold[j]) by {
            lemma_xhold_run(ch, e1, tr, codes, p, l, j);
            let h0 = tr[p as int].hold[j];
            assert(clive(d, h0));
            assert(hh.tags[h0 as int] == d.tags[h0 as int]);
        }
    }
    if g.kind == 2u8 {
        lemma_count_grows(evs, p as int, l as int);
        lemma_shape_run(evs, p as int, l as int);
        assert(same_shape(tree_run(evs.take(l as int))->Ok_0.nodes[g.t], tree_run(evs.take(
            p as int))->Ok_0.nodes[g.t]));
    }
}

/// Into the iteration of the head `h` that holds the goal: the path there keeps the goal.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cinv_iter(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), chk: spec_fn(nat) -> u8, c: CCtx, i: nat, p: nat, d: XDrv,
    g: CGoal, de: XDrv, h: int)
    requires
        cloopf(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g, de),
        0 <= h,
        h + 1 < lx[i as int].len(),
        lx[i as int][h] <= g.pos < lx[i as int][h + 1],
        h == 0 || cgood(tr, lx[i as int], de, lx[i as int][0], rts(i), h),
    ensures
        khead_result(de.s, chead_x(tr, lx, rts, i, h, de).s),
        cinv(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, CCtx { id: i as int, it: h, snap: de.s },
            (i + 1) as nat, lx[i as int][h], chead_x(tr, lx, rts, i, h, de), g),
{
    hide(crel);
    hide(ckhc);
    hide(cset);
    hide(cagree);
    hide(khead_result);
    hide(klatch);
    hide(chead_x);
    let ls = lx[i as int];
    let l = ls[h];
    let hh = chead_x(tr, lx, rts, i, h, de);
    let c2 = CCtx { id: i as int, it: h, snap: de.s };
    lemma_cloop_head(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g, de, h);
    assert(cinv(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g));
    assert(lx_ok(evs, lx, lp)) by {
        reveal(cset);
    }
    assert(cheads(evs, ls));
    assert(g.kind != 1u8) by {
        if g.kind == 1u8 {
            let e = cend_of(evs, lx, c);
            assert(g.pos == e);
            assert(ls[ls.len() - 1] <= e) by {
                if c.id >= 0 {
                    assert(lp[i as int].0 >= 0);
                } else {
                    assert(cheads(evs, ls));
                }
            }
            assert(ls[h + 1] <= ls[ls.len() - 1]) by {
                if h + 1 < ls.len() - 1 {
                    assert(ls[h + 1] < ls[ls.len() - 1]);
                }
            }
        }
    }
    assert(p <= l) by {
        assert(lx[i as int][0] <= l) by {
            if h > 0 {
                assert(ls[0] < ls[h]);
            }
        }
    }
    assert(l <= m);
    assert(d.tags.len() <= hh.tags.len());
    assert forall|q: int| 0 <= q < d.tags.len() implies #[trigger] hh.tags[q] == d.tags[q] by {
        assert(de.tags[q] == d.tags[q]);
    }
    lemma_cgoal_carry(ch, evs, tr, codes, m, d0, lx, lp, c.snap, p, d, l, hh, g);
    assert forall|i2: int|
        (i + 1) as nat <= i2 < lx.len() && #[trigger] cin(lp, i2, c2) implies l <= lx[i2][0] by {
        assert(lp[i2].0 == i as int && lp[i2].1 == h);
    }
    assert(g.pos < cend_of(evs, lx, c2));
}

/// Out of the loop execution at its last head, when the goal is after it: the path keeps the
/// goal in the same context.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cinv_exit(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), chk: spec_fn(nat) -> u8, c: CCtx, i: nat, p: nat, d: XDrv,
    g: CGoal, de: XDrv)
    requires
        cloopf(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g, de),
        lx[i as int][lx[i as int].len() - 1] <= g.pos,
        lx[i as int].len() == 1 || cgood(tr, lx[i as int], de, lx[i as int][0], rts(i), lx[
            i as int].len() - 1),
    ensures
        khead_result(de.s, chead_x(tr, lx, rts, i, lx[i as int].len() - 1, de).s),
        cinv(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, (i + 1) as nat, lx[i as int][lx[
            i as int].len() - 1], chead_x(tr, lx, rts, i, lx[i as int].len() - 1, de), g),
{
    hide(crel);
    hide(ckhc);
    hide(cset);
    hide(cagree);
    hide(khead_result);
    hide(klatch);
    hide(chead_x);
    let ls = lx[i as int];
    let h = ls.len() - 1;
    let l = ls[h];
    let hh = chead_x(tr, lx, rts, i, h, de);
    assert(cinv(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g));
    assert(lx_ok(evs, lx, lp)) by {
        reveal(cset);
    }
    assert(cheads(evs, ls));
    assert(0 <= h);
    lemma_cloop_head(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g, de, h);
    assert(p <= l) by {
        assert(lx[i as int][0] <= l) by {
            if h > 0 {
                assert(ls[0] < ls[h]);
            }
        }
    }
    assert(l <= cend_of(evs, lx, c)) by {
        if c.id >= 0 {
            assert(lp[i as int].0 >= 0);
        }
    }
    assert(d.tags.len() <= hh.tags.len());
    assert forall|q: int| 0 <= q < d.tags.len() implies #[trigger] hh.tags[q] == d.tags[q] by {
        assert(de.tags[q] == d.tags[q]);
    }
    lemma_cgoal_carry(ch, evs, tr, codes, m, d0, lx, lp, c.snap, p, d, l, hh, g);
    assert forall|i2: int|
        (i + 1) as nat <= i2 < lx.len() && #[trigger] cin(lp, i2, c) implies l <= lx[i2][0] by {
        assert(cin(lp, i as int, c));
        assert(lp[i as int] == lp[i2]);
    }
}

/// Into the iteration before the first failing latch check: the path's goal becomes that latch.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cinv_latch(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), chk: spec_fn(nat) -> u8, c: CCtx, i: nat, p: nat, d: XDrv,
    g: CGoal, de: XDrv, f: int)
    requires
        cloopf(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g, de),
        1 <= f < lx[i as int].len(),
        lx[i as int][f] <= g.pos,
        f - 1 == 0 || cgood(tr, lx[i as int], de, lx[i as int][0], rts(i), f - 1),
        !klatch(tr[lx[i as int][f] as int].s, de.s, rts(i).0, rts(i).1, rts(i).2, rts(i).3),
    ensures
        khead_result(de.s, chead_x(tr, lx, rts, i, f - 1, de).s),
        cinv(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, CCtx { id: i as int, it: f - 1, snap: de.s },
            (i + 1) as nat, lx[i as int][f - 1], chead_x(tr, lx, rts, i, f - 1, de), CGoal {
            kind: 1u8,
            pos: lx[i as int][f],
            t: 0,
        }),
{
    hide(crel);
    hide(ckhc);
    hide(cset);
    hide(cagree);
    hide(khead_result);
    hide(klatch);
    hide(chead_x);
    let ls = lx[i as int];
    let h = f - 1;
    let l = ls[h];
    let hh = chead_x(tr, lx, rts, i, h, de);
    let c2 = CCtx { id: i as int, it: h, snap: de.s };
    let g2 = CGoal { kind: 1u8, pos: ls[f], t: 0 };
    let b = ls[0];
    assert(cinv(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g));
    assert(lx_ok(evs, lx, lp)) by {
        reveal(cset);
    }
    assert(cheads(evs, ls));
    assert(ls[h] < ls[f]);
    lemma_cloop_head(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g, de, h);
    assert(b <= l) by {
        if h > 0 {
            assert(ls[0] < ls[h]);
        }
    }
    let e1 = evs.take(m as int + 1);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, l);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, b);
    lemma_crel_get(tree_run(evs.take(b as int))->Ok_0, tr[b as int], de, 0);
    assert forall|j: int|
        0 <= j < 6 && #[trigger] kslot(de.s, j).chosen implies j < 2 && kslot(tr[l as int].s,
        j).chosen && clive(hh, tr[l as int].hold[j]) by {
        if j >= 2 {
            lemma_crel_efree(tree_run(evs.take(b as int))->Ok_0, tr[b as int], de, j);
        }
        assert(crel_slot(tr[b as int], de, j));
        reveal(crel);
        lemma_xhold_run(ch, e1, tr, codes, b, l, j);
        let h0 = tr[b as int].hold[j];
        assert(clive(de, h0));
        assert(hh.tags[h0 as int] == de.tags[h0 as int]);
    }
    assert forall|i2: int|
        (i + 1) as nat <= i2 < lx.len() && #[trigger] cin(lp, i2, c2) implies l <= lx[i2][0] by {
        assert(lp[i2].0 == i as int && lp[i2].1 == h);
    }
    assert(cend_of(evs, lx, c2) == ls[f]);
}

/// Into the iteration before the first head where a slot dead at the entry has come back: the
/// path's goal becomes the first initialization of that slot's tag, which it does not know.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_cinv_revive(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), chk: spec_fn(nat) -> u8, c: CCtx, i: nat, p: nat, d: XDrv,
    g: CGoal, de: XDrv, f: int) -> (r: (nat, nat))
    requires
        cloopf(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g, de),
        1 <= f < lx[i as int].len(),
        lx[i as int][f] <= g.pos,
        f - 1 == 0 || cgood(tr, lx[i as int], de, lx[i as int][0], rts(i), f - 1),
        !cnorevive(tr, de, lx[i as int][0], lx[i as int][f]),
    ensures
        khead_result(de.s, chead_x(tr, lx, rts, i, f - 1, de).s),
        cinv(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, CCtx { id: i as int, it: f - 1, snap: de.s },
            (i + 1) as nat, lx[i as int][f - 1], chead_x(tr, lx, rts, i, f - 1, de), CGoal {
            kind: 2u8,
            pos: r.1,
            t: r.0,
        }),
{
    hide(crel);
    hide(ckhc);
    hide(cset);
    hide(cagree);
    hide(khead_result);
    hide(klatch);
    hide(chead_x);
    let ls = lx[i as int];
    let h = f - 1;
    let l = ls[h];
    let lf = ls[f];
    let hh = chead_x(tr, lx, rts, i, h, de);
    let c2 = CCtx { id: i as int, it: h, snap: de.s };
    let b = ls[0];
    assert(cinv(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g));
    assert(lx_ok(evs, lx, lp) && m < evs.len() && no_int(evs) && a5_frames(evs)) by {
        reveal(cset);
    }
    assert(cheads(evs, ls));
    assert(ls[h] < ls[f]);
    lemma_cloop_head(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g, de, h);
    assert(b <= l) by {
        if h > 0 {
            assert(ls[0] < ls[h]);
        }
    }
    let e1 = evs.take(m as int + 1);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, lf);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, l);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, b);
    let ab = tree_run(evs.take(b as int))->Ok_0;
    lemma_crel_get(ab, tr[b as int], de, 0);
    // The slot that came back, and its tag.
    if h == 0 {
        lemma_cnorevive_refl(ab, tr, de, b);
    }
    assert(cnorevive(tr, de, b, l));
    let j = choose|j: int|
        0 <= j < 2 && #[trigger] kslot(tr[b as int].s, j).chosen && !kslot(de.s, j).chosen && !(
        !kslot(tr[lf as int].s, j).protected || !kslot(tr[lf as int].s, j).initialized);
    let t = tr[b as int].hold[j];
    lemma_xhold_run(ch, e1, tr, codes, b, l, j);
    lemma_xhold_run(ch, e1, tr, codes, b, lf, j);
    assert(tr[l as int].hold[j] == t && tr[lf as int].hold[j] == t);
    assert(!kslot(tr[l as int].s, j).protected || !kslot(tr[l as int].s, j).initialized);
    lemma_slot_pi(ch, e1, tr, codes, lf, j);
    lemma_slot_pi(ch, e1, tr, codes, l, j);
    assert(e1.take(l as int) =~= evs.take(l as int));
    assert(e1.take(lf as int) =~= evs.take(lf as int));
    let al = tree_run(evs.take(l as int))->Ok_0;
    let af = tree_run(evs.take(lf as int))->Ok_0;
    assert(af.nodes[t].protected && af.nodes[t].initialized);
    assert(tree_ok(evs.take(lf as int))) by {
        lemma_tree_take_ok(evs, lf as int, m as int);
    }
    if !al.nodes[t].protected {
        lemma_stays_unprotected(evs, l as int, lf as int, t);
    }
    assert(!al.nodes[t].initialized);
    let pos = lemma_first_init_at(evs, l as int, lf as int, t);
    // The tag is unknown to the path.
    assert(crel_slot(tr[b as int], de, j));
    assert(!clive(de, t)) by {
        reveal(crel);
    }
    assert(t < de.tags.len()) by {
        reveal(crel);
        lemma_cctx_run(ch, e1, tr, codes, b);
        lemma_cctx_get(ab, tr[b as int]);
    }
    assert(hh.tags[t as int] == de.tags[t as int]);
    assert forall|i2: int|
        (i + 1) as nat <= i2 < lx.len() && #[trigger] cin(lp, i2, c2) implies l <= lx[i2][0] by {
        assert(lp[i2].0 == i as int && lp[i2].1 == h);
    }
    assert(cend_of(evs, lx, c2) == ls[f]);
    (t, pos as nat)
}

/// The case analysis: a path related to the instance, with a goal it can reach, has a plan with
/// which it reports.
pub proof fn lemma_cmain(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, rts: spec_fn(nat) -> (u8, u8, u8, u8),
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, c: CCtx, i: nat, p: nat, d: XDrv,
    g: CGoal) -> (plan: spec_fn(nat) -> int)
    requires
        cinv(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g),
    ensures
        cfrom(evs, tr, lx, lp, rts, rho, chk, plan, c, i, p, d),
    decreases lx.len() - i, 2nat,
{
    hide(cinv);
    hide(cst);
    hide(ccode);
    hide(klatch);
    if i >= lx.len() {
        lemma_cgoal_end(ch, evs, tr, codes, m, d0, lx, lp, rts, rho, chk, c, i, p, d, g);
        let e = cend_of(evs, lx, c);
        assert(g.kind == 1u8 ==> g.pos == e && c.id >= 0) by {
            reveal(cinv);
        }
        if g.kind != 1u8 {
            assert(g.pos < e) by {
                reveal(cinv);
            }
            let q = choose|q: nat| p <= q < g.pos + 1 && #[trigger] ccode(chk, evs, rho, p, q, d)
                != WATCHED_OK;
            assert(crep(chk, evs, rho, p, e, d));
        }
        |x: nat| 0int
    } else if !cin(lp, i as int, c) {
        assert(cinv(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, (i + 1) as nat, p, d, g)) by {
            reveal(cinv);
        }
        lemma_cmain(ch, evs, tr, codes, m, d0, lx, lp, rts, rho, chk, c, (i + 1) as nat, p, d, g)
    } else {
        lemma_cloop(ch, evs, tr, codes, m, d0, lx, lp, rts, rho, chk, c, i, p, d, g)
    }
}

/// The case analysis at loop execution `i`.
pub proof fn lemma_cloop(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, rts: spec_fn(nat) -> (u8, u8, u8, u8),
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, c: CCtx, i: nat, p: nat, d: XDrv,
    g: CGoal) -> (plan: spec_fn(nat) -> int)
    requires
        cinv(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g),
        i < lx.len(),
        cin(lp, i as int, c),
    ensures
        cfrom(evs, tr, lx, lp, rts, rho, chk, plan, c, i, p, d),
    decreases lx.len() - i, 1nat,
{
    hide(cinv);
    hide(cst);
    hide(ccode);
    hide(klatch);
    hide(cnorevive);
    hide(cgood);
    hide(chead_x);
    hide(khead_result);
    hide(cloopf);
    hide(crel);
    hide(ckhc);
    hide(cset);
    hide(cagree);
    let ls = lx[i as int];
    let b = ls[0];
    let n = ls.len();
    let r = rts(i);
    assert(cset(ch, evs, tr, codes, m, d0, lx, lp) && p <= b && p <= g.pos && g.pos <= m) by {
        reveal(cinv);
    }
    assert(lx_ok(evs, lx, lp)) by {
        reveal(cset);
    }
    assert(cheads(evs, ls));
    assert(ls[n - 1] <= cend_of(evs, lx, c)) by {
        reveal(cinv);
        if c.id >= 0 {
            assert(lp[i as int].0 >= 0);
        }
    }
    assert(b <= ls[n - 1]) by {
        if n > 1 {
            assert(ls[0] < ls[n - 1]);
        }
    }
    if g.pos < b {
        lemma_cgoal_end(ch, evs, tr, codes, m, d0, lx, lp, rts, rho, chk, c, i, p, d, g);
        assert(g.kind != 1u8) by {
            reveal(cinv);
        }
        let q = choose|q: nat| p <= q < g.pos + 1 && #[trigger] ccode(chk, evs, rho, p, q, d)
            != WATCHED_OK;
        assert(crep(chk, evs, rho, p, b, d));
        return |x: nat| 0int;
    }
    if crep(chk, evs, rho, p, b, d) {
        return |x: nat| 0int;
    }
    assert forall|q: nat| p <= q < b implies #[trigger] ccode(chk, evs, rho, p, q, d)
        == WATCHED_OK by {}
    let e1 = evs.take(m as int + 1);
    assert(cagree(ch, chk, e1, tr, 0, m as int) && crel(tree_run(evs.take(p as int))->Ok_0,
        tr[p as int], d) && ckhc(d)) by {
        reveal(cinv);
    }
    lemma_cagree_sub(ch, chk, e1, tr, 0, m as int, p as int, b as int);
    lemma_cseg_x(ch, evs, tr, codes, m, d0, lx, lp, rho, chk, p, b, d);
    let de = cst(chk, evs, rho, p, b, d);
    assert(cloopf(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g, de)) by {
        reveal(cloopf);
    }
    let ht = lemma_cfind_seg(ls, g.pos, 0);
    let fo = lemma_cbad(tr, ls, de, b, r, ht, 1);
    let h: int = match fo {
        None => ht,
        Some(f) => f - 1,
    };
    let hh = chead_x(tr, lx, rts, i, h, de);
    let sub: spec_fn(nat) -> int;
    match fo {
        None => {
            if ht + 1 < n {
                lemma_cinv_iter(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g, de,
                    ht);
                sub = lemma_cmain(ch, evs, tr, codes, m, d0, lx, lp, rts, rho, chk, CCtx {
                    id: i as int,
                    it: ht,
                    snap: de.s,
                }, (i + 1) as nat, ls[ht], hh, g);
            } else {
                lemma_cinv_exit(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g, de);
                sub = lemma_cmain(ch, evs, tr, codes, m, d0, lx, lp, rts, rho, chk, c, (i + 1) as nat,
                    ls[ht], hh, g);
            }
        },
        Some(f) => {
            assert(ls[f] <= ls[ht]) by {
                if f < ht {
                    assert(ls[f] < ls[ht]);
                }
            }
            assert(f - 1 == 0 || cgood(tr, ls, de, b, r, f - 1));
            if !klatch(tr[ls[f] as int].s, de.s, r.0, r.1, r.2, r.3) {
                lemma_cinv_latch(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d, g, de, f);
                sub = lemma_cmain(ch, evs, tr, codes, m, d0, lx, lp, rts, rho, chk, CCtx {
                    id: i as int,
                    it: f - 1,
                    snap: de.s,
                }, (i + 1) as nat, ls[f - 1], hh, CGoal { kind: 1u8, pos: ls[f], t: 0 });
            } else {
                assert(!cnorevive(tr, de, b, ls[f])) by {
                    reveal(cgood);
                }
                let tp = lemma_cinv_revive(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, i, p, d,
                    g, de, f);
                sub = lemma_cmain(ch, evs, tr, codes, m, d0, lx, lp, rts, rho, chk, CCtx {
                    id: i as int,
                    it: f - 1,
                    snap: de.s,
                }, (i + 1) as nat, ls[f - 1], hh, CGoal { kind: 2u8, pos: tp.1, t: tp.0 });
            }
        },
    }
    let plan = |x: nat| if x == i { h } else { sub(x) };
    if h + 1 < n {
        lemma_cfrom_plan(evs, tr, lx, lp, rts, rho, chk, sub, plan, CCtx {
            id: i as int,
            it: h,
            snap: de.s,
        }, (i + 1) as nat, ls[h], hh);
    } else {
        lemma_cfrom_plan(evs, tr, lx, lp, rts, rho, chk, sub, plan, c, (i + 1) as nat, ls[h], hh);
    }
    assert(plan(i) == h);
    plan
}

// =============================================================================================
// Theorem 25
// =============================================================================================

/// The whole run as a context.
pub open spec fn ctop(d0: XDrv) -> CCtx {
    CCtx { id: -1, it: 0, snap: d0.s }
}

/// With the resets `rho`, some path of the check (a plan of heads, with the slot choices `chk`)
/// reports.
pub open spec fn ccatch(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), chk: spec_fn(nat) -> u8, d0: XDrv,
    rho: spec_fn(nat) -> bool) -> bool {
    exists|plan: spec_fn(nat) -> int|
        #[trigger] cfrom(evs, tr, lx, lp, rts, rho, chk, plan, ctop(d0), 0, 0, d0)
}

/// Theorem 25 (several and nested loops, `k = 0`). Take a run of events without pointers created
/// from integers, that follows Kani's frames (A5), which the tree accepts up to its last event
/// and rejects at its last event, with loop executions `lx` placed by `lp` (`lx_ok`: each at top
/// level or inside one iteration of another, in order), each of which ends no protector of a tag
/// older than it (L2) and leaves the tags its iterations create unprotected at its heads (L4).
/// Then for any start of the code without exposure slots, and any roots of each loop, some
/// instance reports at an event `m` (theorem 20), and Kani's contract check catches it: whatever
/// pointers the paths reset (`rho`), some path of the check (a plan of heads, with the slot
/// choices `cchk` and head states the heads can produce) reports, or fails a latch check.
pub proof fn theorem_kcontract_multi(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat) -> (u8, u8, u8, u8))
    requires
        xinit(d0),
        d0.s.expose_slots == 0,
        no_int(evs),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
        lx_ok(evs, lx, lp),
        forall|i: int| 0 <= i < lx.len() ==> #[trigger] cloop(evs, lx[i]),
    ensures
        exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
            #[trigger] xreport(ch, evs, tr, codes, m, d0) && forall|rho: spec_fn(nat) -> bool|
                #[trigger] ccatch(evs, tr, lx, lp, rts, cchk(ch, tr[m as int]), d0, rho),
{
    hide(xreport);
    hide(cfrom);
    hide(cinv);
    theorem_kcomplete_noexp(evs, d0);
    let (ch, tr, codes, m) = choose|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
        #[trigger] xreport_noexp(ch, evs, tr, codes, m, d0);
    assert(xreport(ch, evs, tr, codes, m, d0));
    let kk = (evs.len() - 1) as int;
    assert(m < evs.len() && tr[0] == d0) by {
        reveal(xreport);
    }
    assert(evs.drop_last() =~= evs.take(kk));
    lemma_tree_take_ok(evs, m as int, kk);
    assert(cset(ch, evs, tr, codes, m, d0, lx, lp));
    let chk = cchk(ch, tr[m as int]);
    let e1 = evs.take(m as int + 1);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, m);
    lemma_cagree(ch, e1, tr, codes, 0, m);
    assert(evs.take(0) =~= Seq::<TEv>::empty());
    lemma_crel_start(d0);
    let c = ctop(d0);
    let g = CGoal { kind: 0u8, pos: m, t: 0 };
    assert(cinv(ch, evs, tr, codes, m, d0, lx, lp, rts, chk, c, 0, 0, d0, g)) by {
        reveal(cinv);
    }
    assert forall|rho: spec_fn(nat) -> bool| #[trigger] ccatch(evs, tr, lx, lp, rts, chk, d0, rho)
        by {
        let plan = lemma_cmain(ch, evs, tr, codes, m, d0, lx, lp, rts, rho, chk, c, 0, 0, d0, g);
        assert(cfrom(evs, tr, lx, lp, rts, rho, chk, plan, ctop(d0), 0, 0, d0));
    }
}

/// Theorem 25 with the frame model in place of A5, L2 and L4: each loop execution's heads are in
/// the code of one frame (`kf`), before the run's last event.
pub proof fn theorem_kcontract_multi_frames(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat) -> (u8, u8, u8, u8), fs: Seq<Frame>,
    kf: spec_fn(nat) -> int)
    requires
        xinit(d0),
        d0.s.expose_slots == 0,
        no_int(evs),
        frames_ok(evs, fs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
        lx_ok(evs, lx, lp),
        forall|i: int|
            0 <= i < lx.len() ==> #[trigger] fheads(fs, kf(i as nat), lx[i]) && lx[i][lx[i].len()
                - 1] < evs.len(),
    ensures
        exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
            #[trigger] xreport(ch, evs, tr, codes, m, d0) && forall|rho: spec_fn(nat) -> bool|
                #[trigger] ccatch(evs, tr, lx, lp, rts, cchk(ch, tr[m as int]), d0, rho),
{
    lemma_frames_a5(evs, fs);
    assert forall|i: int| 0 <= i < lx.len() implies #[trigger] cloop(evs, lx[i]) by {
        assert(fheads(fs, kf(i as nat), lx[i]));
        assert(cheads(evs, lx[i]));
        lemma_frames_cloop(evs, fs, kf(i as nat), lx[i]);
    }
    theorem_kcontract_multi(evs, d0, lx, lp, rts);
}

} // verus!
