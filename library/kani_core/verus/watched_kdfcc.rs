// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Kani's check of a loop contract as CBMC runs it, without exposure slots (`k = 0`).
//!
//! CBMC checks a loop with a contract in two passes (`dfcc_instrument_loop`): a base pass runs the
//! head and the first iteration from the state where the loop starts, then `STEP` asserts the
//! invariant there, havocs the loop's write set and assumes the invariant, and a step pass runs
//! the head and one iteration from the havocked state, then stops; the code after the loop is
//! reached from the step pass (or from the base pass, if the loop runs no iteration). Both passes
//! start from the slot choices made before the loop, and the head takes its state from the
//! snapshot taken where the loop starts. A path of theorem 23 through a head `h >= 1` (or after
//! the loop, when the loop runs) is the step pass of a run whose base pass ran first.
//!
//! The base pass can always be run to its latch or to a report: without exposure slots no
//! exposure stops a run, the head can take the snapshot itself (`lemma_khead_snapshot`), which
//! passes the head's check and the `usable` clauses' assumptions, and a contract run exists for
//! any resets (`lemma_crun_exists`). Its latch check then fails, which is a report, or passes,
//! and the step pass follows. The base pass's choices are for the tags the first iteration
//! creates, which the step pass never meets, and the head forgets its effects, so the step pass
//! is theorem 23's path.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{WatchedSlot, slot_empty_fn, WATCHED_OK, WATCHED_UNKNOWN_TAG};
use crate::watched_compose::{no_int, no_int_ev};
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kloop::*;
use crate::watched_kwild::*;
use crate::watched_kperm::*;
use crate::watched_kinst::*;
use crate::watched_knoexp::*;
use crate::watched_kloopr::*;
use crate::watched_kcontract::*;
use crate::watched_kcontractr::*;
use crate::watched_kcontract6::*;
use crate::watched_kvirt::*;
use crate::watched_kwt::*;
use crate::watched_kcontract6r::*;
use crate::watched_kmulti6r::lemma_kusable_self;

verus! {

// =============================================================================================
// The base pass
// =============================================================================================

/// A head state that the head can produce from the snapshot `dp` with the roots `r` and passes
/// the head's check and the `usable` clauses' assumptions; the head keeps the snapshot's tags.
pub open spec fn cbase_head(dp: XDrv, hb: XDrv, us: Seq<(nat, bool)>, r: (u8, u8, u8, u8)) -> bool {
    &&& exists|vv: u8, va: u8, vf: u8, vc: u8, vi: u8, vu: bool|
        hb.s == #[trigger] khead(dp.s, r.0, r.1, r.2, r.3, vv, va, vf, vc, vi, vu)
    &&& khead_result(dp.s, hb.s)
    &&& kusable_ok(hb.s, dp.s, dp.tags, us)
    &&& hb.tags == dp.tags
}

/// The base pass of a loop's check: the head state `hb`, then a contract run over the first
/// iteration's events `l0..l0 + rsb.len()` with the resets `rsb`.
pub open spec fn cbase_run(chkb: spec_fn(nat) -> u8, evs: Seq<TEv>, dp: XDrv, l0: nat,
    rsb: Seq<bool>, us: Seq<(nat, bool)>, r: (u8, u8, u8, u8), hb: XDrv, ctrb: Seq<XDrv>,
    ccodesb: Seq<u8>) -> bool {
    &&& cbase_head(dp, hb, us, r)
    &&& ctrace_at(chkb, evs, l0 as int, rsb, hb, ctrb, ccodesb)
}

/// The base pass reports: a verdict that is not `OK`, or, every verdict `OK`, the latch check
/// at the first iteration's end fails.
pub open spec fn cbase_reports(dp: XDrv, rsb: Seq<bool>, us: Seq<(nat, bool)>,
    r: (u8, u8, u8, u8), ctrb: Seq<XDrv>, ccodesb: Seq<u8>) -> bool {
    ||| exists|q: int| 0 <= q < rsb.len() && #[trigger] ccodesb[q] != WATCHED_OK
    ||| !klatch_u(ctrb[rsb.len() as int].s, dp.s, dp.tags, us, r.0, r.1, r.2, r.3)
}

/// The base pass passes: every verdict `OK`, and the latch check passes, so `STEP` follows.
pub open spec fn cbase_passes(dp: XDrv, rsb: Seq<bool>, us: Seq<(nat, bool)>,
    r: (u8, u8, u8, u8), ctrb: Seq<XDrv>, ccodesb: Seq<u8>) -> bool {
    &&& forall|q: int| 0 <= q < rsb.len() ==> #[trigger] ccodesb[q] == WATCHED_OK
    &&& klatch_u(ctrb[rsb.len() as int].s, dp.s, dp.tags, us, r.0, r.1, r.2, r.3)
}

/// The run before the loop: the code's run over the events before `b`, from `d0`, with every
/// verdict `OK`.
pub open spec fn cpre6(evs: Seq<TEv>, d0: XDrv, b: nat, chp: spec_fn(nat) -> u8, trp: Seq<XDrv>,
    codesp: Seq<u8>) -> bool {
    &&& xtrace(chp, evs.take(b as int), trp, codesp)
    &&& trp[0] == d0
    &&& forall|q: int| 0 <= q < b ==> #[trigger] codesp[q] == WATCHED_OK
}

/// Kani's check of the loop with heads `ls`, as CBMC runs it, reports along the path through
/// head `ls[h]` (the iteration from it, or the code after the loop for the last head), with the
/// resets `rsb` of the base pass and `rs` of the step pass, the roots `rb` of the base pass and
/// `r` of the step pass. Through the first head, the path is the base pass (theorem 23's path
/// from `ls[0]`). Through a later head, the base pass runs first: it reports, or it passes and
/// theorem 23's path from `ls[h]`, after the same run before the loop, reports.
pub open spec fn cdcheck(evs: Seq<TEv>, d0: XDrv, ls: Seq<nat>, h: int, rsb: Seq<bool>,
    rs: Seq<bool>, latch: bool, us: Seq<(nat, bool)>, rb: (u8, u8, u8, u8), r: (u8, u8, u8, u8)) -> bool {
    exists|chp: spec_fn(nat) -> u8, trp: Seq<XDrv>, codesp: Seq<u8>, x: KState, hd: XDrv,
        chk: spec_fn(nat) -> u8, n: nat, ctr: Seq<XDrv>, ccodes: Seq<u8>, chkb: spec_fn(nat) -> u8,
        hb: XDrv, ctrb: Seq<XDrv>, ccodesb: Seq<u8>|
        #[trigger] cdpath(evs, d0, ls, h, rsb, rs, latch, us, rb, r, chp, trp, codesp, x, hd, chk,
            n, ctr, ccodes, chkb, hb, ctrb, ccodesb)
}

pub open spec fn cdpath(evs: Seq<TEv>, d0: XDrv, ls: Seq<nat>, h: int, rsb: Seq<bool>,
    rs: Seq<bool>, latch: bool, us: Seq<(nat, bool)>, rb: (u8, u8, u8, u8), r: (u8, u8, u8, u8),
    chp: spec_fn(nat) -> u8, trp: Seq<XDrv>, codesp: Seq<u8>, x: KState, hd: XDrv,
    chk: spec_fn(nat) -> u8, n: nat, ctr: Seq<XDrv>, ccodes: Seq<u8>, chkb: spec_fn(nat) -> u8,
    hb: XDrv, ctrb: Seq<XDrv>, ccodesb: Seq<u8>) -> bool {
    let b = ls[0];
    let dp = trp[b as int];
    let step = cpath6(evs, d0, b, ls[h], rs, latch, us, r.0, r.1, r.2, r.3, chp, trp, codesp, x, hd,
        chk, n, ctr, ccodes);
    &&& 0 <= h < ls.len()
    &&& cpre6(evs, d0, b, chp, trp, codesp)
    &&& (h == 0 ==> step)
    &&& (h > 0 ==> {
        &&& cbase_run(chkb, evs, dp, b, rsb, us, rb, hb, ctrb, ccodesb)
        &&& rsb.len() == ls[1] - b
        &&& (cbase_reports(dp, rsb, us, rb, ctrb, ccodesb) || (cbase_passes(dp, rsb, us, rb,
            ctrb, ccodesb) && step))
    })
}

/// The check of the iteration from `ls[i]`, which contains event `m`, as CBMC runs it, reports
/// at or before `m`, whatever pointers either pass resets.
pub open spec fn cseg_caughtd(evs: Seq<TEv>, d0: XDrv, ls: Seq<nat>, us: Seq<(nat, bool)>, i: int,
    m: nat, rb: (u8, u8, u8, u8), r: (u8, u8, u8, u8)) -> bool {
    &&& 0 <= i < ls.len()
    &&& ls[i] <= m < evs.len()
    &&& i + 1 == ls.len() || m < ls[i + 1]
    &&& forall|rsb: Seq<bool>, rs: Seq<bool>|
        rsb.len() == (if ls.len() > 1 { ls[1] - ls[0] } else { 0int }) && rs.len() == m + 1
            - ls[i] ==> #[trigger] cdcheck(evs, d0, ls, i, rsb, rs, false, us, rb, r)
}

/// The check of the iteration from `ls[j - 1]`, as CBMC runs it, reports in it or fails the
/// latch check at its end, whatever pointers either pass resets.
pub open spec fn citer_caughtd(evs: Seq<TEv>, d0: XDrv, ls: Seq<nat>, us: Seq<(nat, bool)>,
    j: int, rb: (u8, u8, u8, u8), r: (u8, u8, u8, u8)) -> bool {
    &&& 0 < j < ls.len()
    &&& forall|rsb: Seq<bool>, rs: Seq<bool>|
        rsb.len() == ls[1] - ls[0] && rs.len() == ls[j] - ls[j - 1] ==> #[trigger] cdcheck(evs,
            d0, ls, j - 1, rsb, rs, true, us, rb, r)
}

/// Kani's check of the loop, as CBMC runs it, reports.
pub open spec fn ccaughtd(evs: Seq<TEv>, d0: XDrv, ls: Seq<nat>, us: Seq<(nat, bool)>,
    rb: (u8, u8, u8, u8), r: (u8, u8, u8, u8)) -> bool {
    ||| exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
        #[trigger] xreport(ch, evs, tr, codes, m, d0) && m < ls[0]
    ||| exists|i: int, m: nat| #[trigger] cseg_caughtd(evs, d0, ls, us, i, m, rb, r)
    ||| exists|j: int| #[trigger] citer_caughtd(evs, d0, ls, us, j, rb, r)
}

/// The state where the loop starts, on the run before it, without exposure slots: its slots are
/// consistent, so the head can take it as it is, and it has no exposure slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cpre6_entry(evs: Seq<TEv>, d0: XDrv, b: nat, chp: spec_fn(nat) -> u8,
    trp: Seq<XDrv>, codesp: Seq<u8>)
    requires
        cpre6(evs, d0, b, chp, trp, codesp),
        d0.s.expose_slots == 0,
        a5_frames(evs),
        b <= evs.len(),
        tree_ok(evs.take(b as int)),
    ensures
        kall_raw_ok(trp[b as int].s),
        trp[b as int].s.expose_slots == 0,
{
    let e0 = evs.take(b as int);
    lemma_a5_prefix(evs, b);
    assert(e0.take(b as int) =~= e0);
    lemma_kraw_ok_run(chp, e0, trp, codesp, b);
    lemma_xexpose_slots_run(chp, e0, trp, codesp, b);
}

/// The base pass of the loop's check, from the state `dp` where the loop starts, reports or passes
/// (`STEP` follows) for any resets: the head takes `dp` as it is.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cbase_exists(evs: Seq<TEv>, dp: XDrv, b: nat, rsb: Seq<bool>,
    us: Seq<(nat, bool)>, rb: (u8, u8, u8, u8)) -> (w: (spec_fn(nat) -> u8, XDrv, Seq<XDrv>, Seq<u8>))
    requires
        kall_raw_ok(dp.s),
        dp.s.expose_slots == 0,
        b + rsb.len() <= evs.len(),
    ensures
        cbase_run(w.0, evs, dp, b, rsb, us, rb, w.1, w.2, w.3),
        cbase_reports(dp, rsb, us, rb, w.2, w.3) || cbase_passes(dp, rsb, us, rb, w.2, w.3),
{
    hide(khead);
    hide(klatch_u);
    let chkb = |n: nat| 6u8;
    lemma_khead_snapshot(dp.s, rb.0, rb.1, rb.2, rb.3);
    lemma_kusable_self(dp.s, dp.s, dp.tags, us);
    let hb = dp;
    assert(hb.s == khead(dp.s, rb.0, rb.1, rb.2, rb.3, kvalid(dp.s), 0u8, 0u8, 0u8, 0u8, false));
    assert(cbase_head(dp, hb, us, rb));
    lemma_crun_exists(chkb, evs, b as int, rsb, hb);
    let (ctrb, ccodesb) = choose|ctr: Seq<XDrv>, ccodes: Seq<u8>| ctrace_at(chkb, evs, b as int,
        rsb, hb, ctr, ccodes);
    assert(cbase_run(chkb, evs, dp, b, rsb, us, rb, hb, ctrb, ccodesb));
    if !(forall|q: int| 0 <= q < rsb.len() ==> #[trigger] ccodesb[q] == WATCHED_OK) {
        let q = choose|q: int| !(0 <= q < rsb.len() ==> #[trigger] ccodesb[q] == WATCHED_OK);
        assert(0 <= q < rsb.len() && ccodesb[q] != WATCHED_OK);
        assert(cbase_reports(dp, rsb, us, rb, ctrb, ccodesb));
    }
    (chkb, hb, ctrb, ccodesb)
}

/// A path of theorem 23 through `ls[h]` is a path of the check as CBMC runs it: through the first
/// head it is the base pass; through a later one, the base pass runs first and reports or passes.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_cdcheck_of(evs: Seq<TEv>, d0: XDrv, ls: Seq<nat>, h: int, rsb: Seq<bool>,
    rs: Seq<bool>, latch: bool, us: Seq<(nat, bool)>, rb: (u8, u8, u8, u8), r: (u8, u8, u8, u8))
    requires
        d0.s.expose_slots == 0,
        a5_frames(evs),
        cheads(evs, ls),
        ls[0] < evs.len(),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        0 <= h < ls.len(),
        h > 0 ==> rsb.len() == ls[1] - ls[0],
        ccheck6(evs, d0, ls[0], ls[h], rs, latch, us, r.0, r.1, r.2, r.3),
    ensures
        cdcheck(evs, d0, ls, h, rsb, rs, latch, us, rb, r),
{
    hide(cpath6);
    hide(cbase_run);
    hide(cbase_reports);
    hide(cbase_passes);
    let b = ls[0];
    let kk = (evs.len() - 1) as int;
    let (chp, trp, codesp, x, hd, chk, n, ctr, ccodes) = choose|chp: spec_fn(nat) -> u8,
        trp: Seq<XDrv>, codesp: Seq<u8>, x: KState, hd: XDrv, chk: spec_fn(nat) -> u8, n: nat,
        ctr: Seq<XDrv>, ccodes: Seq<u8>|
        #[trigger] cpath6(evs, d0, b, ls[h], rs, latch, us, r.0, r.1, r.2, r.3, chp, trp, codesp, x,
            hd, chk, n, ctr, ccodes);
    assert(cpre6(evs, d0, b, chp, trp, codesp)) by {
        reveal(cpath6);
    }
    assert(evs.drop_last() =~= evs.take(kk));
    lemma_tree_take_ok(evs, b as int, kk);
    if h == 0 {
        let chkb = |q: nat| 6u8;
        let hb = trp[b as int];
        let ctrb = Seq::<XDrv>::empty();
        let ccodesb = Seq::<u8>::empty();
        assert(cdpath(evs, d0, ls, h, rsb, rs, latch, us, rb, r, chp, trp, codesp, x, hd, chk, n,
            ctr, ccodes, chkb, hb, ctrb, ccodesb));
    } else {
        let dp = trp[b as int];
        lemma_cpre6_entry(evs, d0, b, chp, trp, codesp);
        assert(b + rsb.len() <= evs.len()) by {
            assert(ls[1] <= ls[ls.len() - 1]) by {
                if 1 < ls.len() - 1 {
                    assert(ls[1] < ls[ls.len() - 1]);
                }
            }
        }
        let (chkb, hb, ctrb, ccodesb) = lemma_cbase_exists(evs, dp, b, rsb, us, rb);
        assert(cdpath(evs, d0, ls, h, rsb, rs, latch, us, rb, r, chp, trp, codesp, x, hd, chk, n,
            ctr, ccodes, chkb, hb, ctrb, ccodesb)) by {
            if !cbase_reports(dp, rsb, us, rb, ctrb, ccodesb) {
                assert(cbase_passes(dp, rsb, us, rb, ctrb, ccodesb));
            }
        }
    }
}

// =============================================================================================
// Theorem 27
// =============================================================================================

/// Theorem 27 (one loop, as CBMC runs the check, `k = 0`). Under theorem 23's hypotheses, for a
/// start `d0` of the code without exposure slots (Kani's start when the program creates no
/// pointer from an integer), and any roots `rb` of the base pass and `r` of the step pass,
/// Kani's contract check reports as CBMC runs it, in two passes: the code's run before the loop
/// reports; or, for the iteration that contains the report of theorem 20's instance, or for the
/// iteration whose latch check fails first, whatever pointers the two passes reset, the base
/// pass (the first iteration from the state where the loop starts) reports, or passes and the
/// step pass through that iteration reports in it or fails its latch check.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn theorem_kcontract_dfcc(evs: Seq<TEv>, d0: XDrv, ls: Seq<nat>, us: Seq<(nat, bool)>,
    rb: (u8, u8, u8, u8), r: (u8, u8, u8, u8))
    requires
        xinit(d0),
        d0.s.expose_slots == 0,
        no_int(evs),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
        cloop(evs, ls),
        forall|q: int| 0 <= q < us.len() ==> (#[trigger] us[q]).0 < tree_run(evs.take(
            ls[0] as int))->Ok_0.count,
    ensures
        ccaughtd(evs, d0, ls, us, rb, r),
{
    hide(ccheck6);
    hide(cdcheck);
    hide(xreport);
    theorem_kcontract6(evs, d0, ls, us, r.0, r.1, r.2, r.3);
    assert(cheads(evs, ls));
    if exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
        #[trigger] xreport(ch, evs, tr, codes, m, d0) && m < ls[0] {
    } else if exists|i: int, m: nat| #[trigger] cseg_caught6(evs, d0, ls, us, i, m, r.0, r.1, r.2, r.3) {
        let (i, m) = choose|i: int, m: nat| #[trigger] cseg_caught6(evs, d0, ls, us, i, m, r.0,
            r.1, r.2, r.3);
        assert forall|rsb: Seq<bool>, rs: Seq<bool>|
            rsb.len() == (if ls.len() > 1 { ls[1] - ls[0] } else { 0int }) && rs.len() == m + 1
                - ls[i] implies #[trigger] cdcheck(evs, d0, ls, i, rsb, rs, false, us, rb, r) by {
            assert(ccheck6(evs, d0, ls[0], ls[i], rs, false, us, r.0, r.1, r.2, r.3));
            assert(ls[0] <= ls[i]) by {
                if i > 0 {
                    assert(ls[0] < ls[i]);
                }
            }
            lemma_cdcheck_of(evs, d0, ls, i, rsb, rs, false, us, rb, r);
        }
        assert(cseg_caughtd(evs, d0, ls, us, i, m, rb, r));
    } else {
        let j = choose|j: int| #[trigger] citer_caught6(evs, d0, ls, us, j, r.0, r.1, r.2, r.3);
        assert forall|rsb: Seq<bool>, rs: Seq<bool>|
            rsb.len() == ls[1] - ls[0] && rs.len() == ls[j] - ls[j - 1] implies #[trigger] cdcheck(
            evs, d0, ls, j - 1, rsb, rs, true, us, rb, r) by {
            assert(ccheck6(evs, d0, ls[0], ls[j - 1], rs, true, us, r.0, r.1, r.2, r.3));
            assert(ls[0] < evs.len()) by {
                assert(ls[0] < ls[j]);
            }
            lemma_cdcheck_of(evs, d0, ls, j - 1, rsb, rs, true, us, rb, r);
        }
        assert(citer_caughtd(evs, d0, ls, us, j, rb, r));
    }
}

} // verus!
