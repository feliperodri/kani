// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The loop's values: the program's state at the heads of a run's loop executions, and what CBMC's
//! encoding of a loop contract does with it (the checked iteration).
//!
//! Theorems 27 to 30 take the paths of Kani's check as CBMC runs it (`dfcc_instrument_loop`): a
//! loop execution's base pass runs its first iteration from the state where the loop starts;
//! `STEP` asserts the invariant evaluated there, checks that the loop's write set is included in
//! the enclosing one, havocs the write set and assumes the invariant; and a step pass runs one
//! iteration from there, asserts the invariant where it ends, then stops. Every write of an
//! iteration is checked against the write set. Those paths are the check's only if the havoc
//! can give the step pass the program's values of the head it stands for. This file states that
//! as a property of the run's values (`vhead_ok`), and the checks that make it hold
//! (`vchecks`). It proves, for every loop execution of a run, that the havoc can give every
//! head's values, or that one of CBMC's checks fails on a path that reaches it
//! (`lemma_vnested`), and with theorem 30 that Kani reports every such run that breaks Tree
//! Borrows (theorem 31, `theorem_kcontract_vals`).
//!
//! The model has the program's values only: a store of locations (memory, locals, statics) at
//! each head of each loop execution (`at`), and the locations each iteration writes (`all`, of
//! which `own` outside the executions inside it). Kani's own state (the checks' statics, shadow
//! memory, the tag locals of pointers the loop does not write, the snapshots) is not in it: CBMC's
//! write set holds only targets that the loop's function names, and Kani's statics appear only in
//! functions CBMC does not instrument, so the havoc leaves that state as the base pass left it.
//! The tag locals of pointers the loop writes the head resets to the unknown tag, whatever the
//! havoc gave them. The locals of a loop (`local`: CBMC's loop locals, the locals it declares
//! itself or uses only inside it) are written before they are read in every iteration, so CBMC
//! neither havocs nor checks them, and their values at a head do not matter. The program's own
//! computation is the run's: from the same values outside the loop's locals, an iteration does
//! what it did in the run. A loop that allocates memory is out of the model: CBMC's encoding
//! rejects it.
//!
//! A head is a visit of the loop's head, as for theorem 30's `lx`: the execution's entry, then the
//! end of each iteration that comes back to it. After the last head the loop exits, by its
//! condition there or by a `break` later, in code that `lx` counts after the execution, with the
//! loops that code runs. CBMC checks no invariant there. It checks the write sets of those loops
//! against the exiting loop's, which is included in the enclosing loop's or fails the check at the
//! exiting loop's `STEP`, and their writes likewise: so where the model checks them against the
//! enclosing loop's write set, a check of CBMC's fails whenever the model's does.
//!
//! A failed assertion does not stop a path of CBMC's program: each assertion is checked on the
//! paths that reach it under the assumptions before it. So a path that runs an iteration from
//! the run's values reaches every check of that iteration once the loops inside it are left with
//! the run's values, whatever the order of the checks in the iteration. Kani's own checks
//! assume what they assert, so a path stops after one of them fails: that failure is a report.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_wild::*;
use crate::watched_kwild::*;
use crate::watched_kint::*;
use crate::watched_kintp::*;
use crate::watched_kintr::*;
use crate::watched_kinst::xreport;
use crate::watched_kloopsr::lx_ok;
use crate::watched_kcontractr::*;
use crate::watched_kframes::{Frame, frames_ok, fheads};

verus! {

// =============================================================================================
// The program's values
// =============================================================================================

/// A store: a value for every location of the program's state.
pub type VStore = spec_fn(nat) -> int;

/// The program's values of a run, around its loop executions `lx` (theorem 30's, with their
/// places `lp`), and CBMC's view of each loop's contract.
pub struct VRun {
    /// The values at head `h` of loop execution `i`.
    pub at: spec_fn(nat, nat) -> VStore,
    /// The locations iteration `h` of execution `i` writes, the executions inside it included.
    pub all: spec_fn(nat, nat) -> Set<nat>,
    /// The locations iteration `h` of execution `i` writes outside the executions inside it.
    pub own: spec_fn(nat, nat) -> Set<nat>,
    /// The loop's write set: the targets CBMC's encoding havocs (the `loop_modifies` clause's, or
    /// those it infers), evaluated where execution `i` starts.
    pub ws: spec_fn(nat) -> Set<nat>,
    /// The loop's locals: the locations CBMC's encoding adds to the write set as the loop declares
    /// them, and the locals the loop alone uses.
    pub local: spec_fn(nat) -> Set<nat>,
    /// The loop's invariant, on the program's values at a head (and, for execution `i`, on those
    /// where it started, which `on_entry` names).
    pub inv: spec_fn(nat, VStore) -> bool,
}

/// Iteration `h` of execution `i` exists: it runs from head `h` to head `h + 1`.
pub open spec fn viter(lx: Seq<Seq<nat>>, i: nat, h: nat) -> bool {
    i < lx.len() && h + 1 < lx[i as int].len()
}

/// The write set and the locals of execution `i`: what its iterations may write.
pub open spec fn vframe(v: VRun, i: nat) -> Set<nat> {
    (v.ws)(i).union((v.local)(i))
}

/// The run's values: an iteration changes only the locations it writes, and those are its own or
/// those of an iteration of an execution inside it; the locals of an execution inside another one
/// are locals of the outer one too.
pub open spec fn vrun_ok(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>) -> bool {
    &&& forall|j: nat|
        j < lx.len() && 0 <= (#[trigger] lp[j as int]).0 ==> (v.local)(j).subset_of((v.local)(
            lp[j as int].0 as nat))
    &&& forall|i: nat, h: nat, l: nat|
        #![trigger (v.all)(i, h).contains(l)]
        viter(lx, i, h) && !(v.all)(i, h).contains(l) ==> ((v.at)(i, h + 1))(l) == ((v.at)(i,
            h))(l)
    &&& forall|i: nat, h: nat, l: nat|
        #![trigger (v.all)(i, h).contains(l)]
        viter(lx, i, h) && (v.all)(i, h).contains(l) ==> (v.own)(i, h).contains(l)
            || exists|j: nat, k: nat|
            #![trigger lp[j as int], (v.all)(j, k).contains(l)]
            j < lx.len() && lp[j as int] == (i as int, h as int) && viter(lx, j, k) && (v.all)(
                j,
                k,
            ).contains(l)
}

// =============================================================================================
// CBMC's checks of a loop contract
// =============================================================================================

/// The checks of iteration `h` of execution `i` that its pass makes as it runs: every write of
/// its own is in the write set or to a local of the loop, and the write set of every execution
/// inside it that runs an iteration is included in this one's with its locals
/// (`__write_set_check_inclusion` at that execution's `STEP`).
pub open spec fn vbody_ok(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, i: nat, h: nat) -> bool {
    &&& (v.own)(i, h).subset_of(vframe(v, i))
    &&& forall|j: nat|
        j < lx.len() && #[trigger] lp[j as int] == (i as int, h as int) && lx[j as int].len() >= 2
            ==> (v.ws)(j).subset_of(vframe(v, i))
}

/// The checks CBMC's encoding makes of iteration `h` of execution `i`, wherever a path runs it from
/// the run's values at head `h`: those its pass makes as it runs (`vbody_ok`); for the first
/// iteration, that the invariant held where the execution started (`STEP`'s assertion of
/// `initial_invariant`); and that the invariant holds where the iteration ends (the step pass's
/// assertion at the latch).
pub open spec fn vchecks(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, i: nat, h: nat) -> bool {
    &&& vbody_ok(v, lx, lp, i, h)
    &&& h == 0 ==> (v.inv)(i, (v.at)(i, 0))
    &&& (v.inv)(i, (v.at)(i, h + 1))
}

/// The havoc at `STEP` can give the step pass the run's values at head `h` of execution `i`: they
/// agree, outside the write set and the loop's locals, with the values the base pass ends with
/// (the run's at head 1), and the invariant, which `STEP` assumes, holds there.
pub open spec fn vhead_ok(v: VRun, i: nat, h: nat) -> bool {
    &&& forall|l: nat| !vframe(v, i).contains(l) ==> #[trigger] ((v.at)(i, h))(l) == ((v.at)(i,
        1))(l)
    &&& (v.inv)(i, (v.at)(i, h))
}

// =============================================================================================
// The values along an execution
// =============================================================================================

/// The values at two heads of an execution agree outside a set that holds every location the
/// iterations between them write.
pub proof fn lemma_vframe(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, i: nat, g: nat, h: nat,
    s: Set<nat>)
    requires
        vrun_ok(v, lx, lp),
        g <= h,
        i < lx.len(),
        h < lx[i as int].len(),
        forall|k: nat| g <= k < h ==> (#[trigger] (v.all)(i, k)).subset_of(s),
    ensures
        forall|l: nat| !s.contains(l) ==> #[trigger] ((v.at)(i, h))(l) == ((v.at)(i, g))(l),
    decreases h - g,
{
    if g < h {
        lemma_vframe(v, lx, lp, i, g, (h - 1) as nat, s);
        assert forall|l: nat| !s.contains(l) implies #[trigger] ((v.at)(i, h))(l) == ((v.at)(i, g))(
            l) by {
            let k = (h - 1) as nat;
            assert((v.all)(i, k).subset_of(s));
            assert(!(v.all)(i, k).contains(l));
            assert(viter(lx, i, k));
            assert(((v.at)(i, k + 1))(l) == ((v.at)(i, k))(l));
        }
    }
}

/// A head whose values the havoc can give: every iteration between it and head 1 writes only in
/// the write set or to the loop's locals, and the invariant holds there.
pub proof fn lemma_vhead_frame(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, i: nat, h: nat)
    requires
        vrun_ok(v, lx, lp),
        i < lx.len(),
        2 <= lx[i as int].len(),
        h < lx[i as int].len(),
        forall|k: nat| (if h >= 1 { 1 <= k < h } else { k == 0 }) ==> (#[trigger] (v.all)(i,
            k)).subset_of(vframe(v, i)),
        (v.inv)(i, (v.at)(i, h)),
    ensures
        vhead_ok(v, i, h),
{
    if h >= 1 {
        lemma_vframe(v, lx, lp, i, 1, h, vframe(v, i));
    } else {
        lemma_vframe(v, lx, lp, i, 0, 1, vframe(v, i));
    }
}

// =============================================================================================
// One loop
// =============================================================================================

/// A check of iteration `f` of execution `i` fails on a pass the havoc can give: in the base pass,
/// which runs the first iteration from the values where the execution starts (the iteration's
/// writes, an inner write set, or the invariant `STEP` asserts there), or in the step pass from
/// head `f`, when the havoc can give that head's values (the iteration's writes, an inner write
/// set, or the invariant at its latch).
pub open spec fn vfail_reach(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, i: nat, f: nat)
    -> bool {
    ||| f == 0 && (!vbody_ok(v, lx, lp, i, 0) || !(v.inv)(i, (v.at)(i, 0)))
    ||| vhead_ok(v, i, f) && (!vbody_ok(v, lx, lp, i, f) || !(v.inv)(i, (v.at)(i, f + 1)))
}

/// Execution `i` has no execution inside it.
pub open spec fn vleaf(lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, i: nat) -> bool {
    forall|j: int| 0 <= j < lx.len() ==> (#[trigger] lp[j]).0 != i as int
}

/// An iteration of an execution without one inside it writes only its own locations.
proof fn lemma_vall_own(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, i: nat, h: nat)
    requires
        vrun_ok(v, lx, lp),
        viter(lx, i, h),
        vleaf(lx, lp, i),
    ensures
        (v.all)(i, h).subset_of((v.own)(i, h)),
{
    assert forall|l: nat| #[trigger] (v.all)(i, h).contains(l) implies (v.own)(i, h).contains(l) by {
        if !(v.own)(i, h).contains(l) {
            let jk = choose|j: nat, k: nat|
                #![trigger lp[j as int], (v.all)(j, k).contains(l)]
                j < lx.len() && lp[j as int] == (i as int, h as int) && viter(lx, j, k) && (v.all)(
                    j,
                    k,
                ).contains(l);
            assert(lp[jk.0 as int].0 != i as int);
        }
    }
}

/// The head `g` of a leaf execution whose iterations before it pass their checks: the havoc can
/// give its values.
proof fn lemma_vleaf_head(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, i: nat, g: nat)
    requires
        vrun_ok(v, lx, lp),
        i < lx.len(),
        2 <= lx[i as int].len(),
        g < lx[i as int].len(),
        vleaf(lx, lp, i),
        forall|k: nat| (if g >= 1 { k < g } else { k == 0 }) ==> #[trigger] vbody_ok(v, lx, lp, i, k),
        g >= 1 ==> vchecks(v, lx, lp, i, (g - 1) as nat),
        g == 0 ==> (v.inv)(i, (v.at)(i, 0)),
        forall|k: nat| 1 <= k < g ==> #[trigger] vchecks(v, lx, lp, i, k),
    ensures
        vhead_ok(v, i, g),
{
    assert forall|k: nat| (if g >= 1 { 1 <= k < g } else { k == 0 }) implies (#[trigger] (v.all)(
        i,
        k,
    )).subset_of(vframe(v, i)) by {
        lemma_vall_own(v, lx, lp, i, k);
        assert(vbody_ok(v, lx, lp, i, k));
    }
    lemma_vhead_frame(v, lx, lp, i, g);
}

/// The iterations of leaf execution `i` before `h` pass their checks: the havoc can give every
/// head's values, or a check of a later iteration fails on a pass it can give.
proof fn lemma_vone_from(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, i: nat, h: nat)
    requires
        vrun_ok(v, lx, lp),
        i < lx.len(),
        2 <= lx[i as int].len(),
        h < lx[i as int].len(),
        vleaf(lx, lp, i),
        forall|k: nat| k < h ==> #[trigger] vchecks(v, lx, lp, i, k),
    ensures
        (forall|g: nat| g < lx[i as int].len() ==> #[trigger] vhead_ok(v, i, g)) || exists|f: nat|
            viter(lx, i, f) && #[trigger] vfail_reach(v, lx, lp, i, f),
    decreases lx[i as int].len() - h,
{
    if h + 1 == lx[i as int].len() {
        assert forall|g: nat| g < lx[i as int].len() implies #[trigger] vhead_ok(v, i, g) by {
            assert forall|k: nat| k < h implies #[trigger] vbody_ok(v, lx, lp, i, k) by {
                assert(vchecks(v, lx, lp, i, k));
            }
            if g >= 1 {
                assert(vchecks(v, lx, lp, i, (g - 1) as nat));
            } else {
                assert(vchecks(v, lx, lp, i, 0));
            }
            lemma_vleaf_head(v, lx, lp, i, g);
        }
    } else if vchecks(v, lx, lp, i, h) {
        lemma_vone_from(v, lx, lp, i, h + 1);
    } else {
        assert(viter(lx, i, h));
        assert forall|k: nat| k < h implies #[trigger] vbody_ok(v, lx, lp, i, k) by {
            assert(vchecks(v, lx, lp, i, k));
        }
        if h >= 1 {
            assert(vchecks(v, lx, lp, i, (h - 1) as nat));
            lemma_vleaf_head(v, lx, lp, i, h);
            assert(vfail_reach(v, lx, lp, i, h));
        } else if !vbody_ok(v, lx, lp, i, 0) || !(v.inv)(i, (v.at)(i, 0)) {
            assert(vfail_reach(v, lx, lp, i, 0));
        } else {
            lemma_vleaf_head(v, lx, lp, i, 0);
            assert(vfail_reach(v, lx, lp, i, 0));
        }
    }
}

/// One loop: for a loop execution with no execution inside it, the havoc at `STEP` can give the
/// step pass the run's values at every head, or a check of the first iteration whose checks do not
/// all pass fails on a pass the havoc can give.
pub proof fn lemma_vone_loop(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, i: nat)
    requires
        vrun_ok(v, lx, lp),
        i < lx.len(),
        2 <= lx[i as int].len(),
        vleaf(lx, lp, i),
    ensures
        (forall|g: nat| g < lx[i as int].len() ==> #[trigger] vhead_ok(v, i, g)) || exists|f: nat|
            viter(lx, i, f) && #[trigger] vfail_reach(v, lx, lp, i, f),
{
    lemma_vone_from(v, lx, lp, i, 0);
}


// =============================================================================================
// Nested loops and loops in callees
// =============================================================================================

/// The places of the run's loop executions (as theorem 30's `lx_ok` gives them): the execution an
/// execution is in comes before it, and the place is one of its iterations; the executions at the
/// top have place `(-1, 0)`. A loop in a function called inside an iteration is inside that
/// iteration: CBMC's encoding passes the loop's write set to the call, so the callee's loops check
/// their write sets against it, and its locals join it as the callee declares them.
pub open spec fn vlp_ok(lx: Seq<Seq<nat>>, lp: Seq<(int, int)>) -> bool {
    &&& lp.len() == lx.len()
    &&& forall|j: int| 0 <= j < lx.len() ==> -1 <= (#[trigger] lp[j]).0 < j
    &&& forall|j: int| 0 <= j < lx.len() && (#[trigger] lp[j]).0 < 0 ==> lp[j].1 == 0
    &&& forall|j: int|
        0 <= j < lx.len() && (#[trigger] lp[j]).0 >= 0 ==> 0 <= lp[j].1 && lp[j].1 + 1 < lx[lp[
            j].0].len()
}

/// Execution `j` and the executions inside it pass CBMC's checks: every iteration of `j` passes
/// its own (`vchecks`), and so do the executions inside it, recursively.
pub open spec fn vtree_ok(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, j: nat) -> bool
    decreases lx.len() - j,
{
    forall|h: nat|
        #![trigger viter(lx, j, h)]
        viter(lx, j, h) ==> vchecks(v, lx, lp, j, h) && forall|c: nat|
            #![trigger lp[c as int]]
            j < c < lx.len() && lp[c as int] == (j as int, h as int) ==> vtree_ok(v, lx, lp, c)
}

/// The executions inside iteration `h` of execution `j` pass CBMC's checks, with those inside
/// them.
pub open spec fn vkids_ok(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, j: nat, h: nat)
    -> bool {
    forall|c: nat|
        #![trigger lp[c as int]]
        j < c < lx.len() && lp[c as int] == (j as int, h as int) ==> vtree_ok(v, lx, lp, c)
}

/// A path of CBMC's encoding runs iteration `h` of execution `i` from the run's values at head
/// `h`, once it reaches the start of `i` with the run's values: the base pass for the first
/// iteration; for a later one, the step pass from head `h`, after a base pass whose executions
/// inside the first iteration pass (so that it ends with the run's values at head 1), when the
/// havoc can give head `h`'s values.
pub open spec fn vthrough(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, i: nat, h: nat)
    -> bool {
    h == 0 || (vkids_ok(v, lx, lp, i, 0) && vhead_ok(v, i, h))
}

/// A path of CBMC's encoding reaches the start of execution `j` with the run's values: the
/// executions before it in the same place pass CBMC's checks (so the path leaves each one with the
/// run's values at its last head), and the iteration it is in runs from the run's values, in an
/// execution whose start the path reaches.
pub open spec fn vctx(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, j: nat) -> bool
    decreases j,
{
    &&& forall|c: nat|
        #![trigger lp[c as int]]
        c < j && lp[c as int] == lp[j as int] ==> vtree_ok(v, lx, lp, c)
    &&& if 0 <= lp[j as int].0 < j {
        &&& vctx(v, lx, lp, lp[j as int].0 as nat)
        &&& vthrough(v, lx, lp, lp[j as int].0 as nat, lp[j as int].1 as nat)
    } else {
        true
    }
}

/// A check of CBMC's encoding fails in iteration `f` of execution `j`, on a path that reaches it:
/// the path reaches the start of `j` with the run's values, the executions inside the first
/// iteration and inside iteration `f` pass (so the path runs them with the run's values), and a
/// check of iteration `f` fails on a pass the havoc can give (`vfail_reach`).
pub open spec fn vfail_at(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, j: nat, f: nat)
    -> bool {
    &&& viter(lx, j, f)
    &&& vctx(v, lx, lp, j)
    &&& vkids_ok(v, lx, lp, j, 0)
    &&& vkids_ok(v, lx, lp, j, f)
    &&& vfail_reach(v, lx, lp, j, f)
}

/// The havoc can give the run's values at every head the check uses: the path reaches the start of
/// execution `j` with the run's values, and the havoc at its `STEP` can give every head's.
pub open spec fn vexec_ok(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, j: nat) -> bool {
    &&& vtree_ok(v, lx, lp, j)
    &&& vctx(v, lx, lp, j)
    &&& 2 <= lx[j as int].len() ==> forall|g: nat|
        g < lx[j as int].len() ==> #[trigger] vhead_ok(v, j, g)
}

/// An execution whose iterations pass CBMC's checks, with the executions inside them, writes only
/// in its write set and its locals.
pub proof fn lemma_vtree_frame(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, j: nat)
    requires
        vrun_ok(v, lx, lp),
        vlp_ok(lx, lp),
        j < lx.len(),
        vtree_ok(v, lx, lp, j),
    ensures
        forall|h: nat| viter(lx, j, h) ==> (#[trigger] (v.all)(j, h)).subset_of(vframe(v, j)),
    decreases lx.len() - j,
{
    assert forall|h: nat| viter(lx, j, h) implies (#[trigger] (v.all)(j, h)).subset_of(vframe(
        v,
        j,
    )) by {
        assert(vchecks(v, lx, lp, j, h));
        assert forall|l: nat| (v.all)(j, h).contains(l) implies vframe(v, j).contains(l) by {
            if !(v.own)(j, h).contains(l) {
                let ck = choose|c: nat, k: nat|
                    #![trigger lp[c as int], (v.all)(c, k).contains(l)]
                    c < lx.len() && lp[c as int] == (j as int, h as int) && viter(lx, c, k) && (
                    v.all)(c, k).contains(l);
                let c = ck.0;
                let k = ck.1;
                assert(lp[c as int].0 < c);
                assert(vtree_ok(v, lx, lp, c));
                lemma_vtree_frame(v, lx, lp, c);
                assert((v.all)(c, k).subset_of(vframe(v, c)));
                assert((v.ws)(c).subset_of(vframe(v, j)));
                assert((v.local)(c).subset_of((v.local)(j)));
            }
        }
    }
}

/// An iteration that passes its own checks, and whose executions inside it pass theirs, writes
/// only in the write set and the locals.
proof fn lemma_viter_frame(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, j: nat, h: nat)
    requires
        vrun_ok(v, lx, lp),
        vlp_ok(lx, lp),
        viter(lx, j, h),
        vbody_ok(v, lx, lp, j, h),
        vkids_ok(v, lx, lp, j, h),
    ensures
        (v.all)(j, h).subset_of(vframe(v, j)),
{
    assert forall|l: nat| (v.all)(j, h).contains(l) implies vframe(v, j).contains(l) by {
        if !(v.own)(j, h).contains(l) {
            let ck = choose|c: nat, k: nat|
                #![trigger lp[c as int], (v.all)(c, k).contains(l)]
                c < lx.len() && lp[c as int] == (j as int, h as int) && viter(lx, c, k) && (v.all)(
                    c,
                    k,
                ).contains(l);
            let c = ck.0;
            let k = ck.1;
            assert(lp[c as int].0 < c);
            assert(vtree_ok(v, lx, lp, c));
            lemma_vtree_frame(v, lx, lp, c);
            assert((v.all)(c, k).subset_of(vframe(v, c)));
            assert((v.ws)(c).subset_of(vframe(v, j)));
            assert((v.local)(c).subset_of((v.local)(j)));
        }
    }
}

/// The havoc can give head `g`'s values when the iterations before it pass their checks, with the
/// executions inside them (for head 0, the first iteration's writes and the invariant where the
/// execution starts).
proof fn lemma_vhead_upto(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, j: nat, g: nat)
    requires
        vrun_ok(v, lx, lp),
        vlp_ok(lx, lp),
        j < lx.len(),
        2 <= lx[j as int].len(),
        g < lx[j as int].len(),
        forall|k: nat|
            #![trigger vchecks(v, lx, lp, j, k)] #![trigger vkids_ok(v, lx, lp, j, k)]
            k < g ==> vchecks(v, lx, lp, j, k) && vkids_ok(v, lx, lp, j, k),
        g == 0 ==> vbody_ok(v, lx, lp, j, 0) && vkids_ok(v, lx, lp, j, 0) && (v.inv)(
            j,
            (v.at)(j, 0),
        ),
    ensures
        vhead_ok(v, j, g),
{
    assert forall|k: nat| (if g >= 1 { 1 <= k < g } else { k == 0 }) implies (#[trigger] (v.all)(
        j,
        k,
    )).subset_of(vframe(v, j)) by {
        if g >= 1 {
            assert(vchecks(v, lx, lp, j, k));
        }
        lemma_viter_frame(v, lx, lp, j, k);
    }
    if g >= 1 {
        assert(vchecks(v, lx, lp, j, (g - 1) as nat));
    }
    lemma_vhead_frame(v, lx, lp, j, g);
}

/// The heads of an execution that passes CBMC's checks: the havoc can give every one's values.
proof fn lemma_vtree_heads(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, j: nat)
    requires
        vrun_ok(v, lx, lp),
        vlp_ok(lx, lp),
        j < lx.len(),
        2 <= lx[j as int].len(),
        vtree_ok(v, lx, lp, j),
    ensures
        forall|g: nat| g < lx[j as int].len() ==> #[trigger] vhead_ok(v, j, g),
{
    assert forall|g: nat| g < lx[j as int].len() implies #[trigger] vhead_ok(v, j, g) by {
        assert forall|k: nat| #![trigger vchecks(v, lx, lp, j, k)] #![trigger vkids_ok(v, lx, lp, j, k)] k < g implies vchecks(v, lx, lp, j, k) && vkids_ok(
            v,
            lx,
            lp,
            j,
            k,
        ) by {
            assert(viter(lx, j, k));
        }
        assert(viter(lx, j, 0));
        assert(vchecks(v, lx, lp, j, 0));
        lemma_vhead_upto(v, lx, lp, j, g);
    }
}

/// The first failure in the tree of execution `j`, whose start a path reaches with the run's
/// values (`vctx`), searched from iteration `h`, whose executions before `c` pass: every
/// iteration from `h` on passes CBMC's checks with the executions inside it, or a check fails on a
/// path that reaches it. The search follows the run: an iteration's executions in their order,
/// then the iteration's own checks.
proof fn lemma_vtree_from(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, j: nat, h: nat, c: nat)
    requires
        vrun_ok(v, lx, lp),
        vlp_ok(lx, lp),
        j < c <= lx.len(),
        vctx(v, lx, lp, j),
        forall|k: nat|
            #![trigger vchecks(v, lx, lp, j, k)] #![trigger vkids_ok(v, lx, lp, j, k)]
            k < h && viter(lx, j, k) ==> vchecks(v, lx, lp, j, k) && vkids_ok(
                v,
                lx,
                lp,
                j,
                k,
            ),
        forall|d: nat|
            #![trigger lp[d as int]]
            j < d < c && lp[d as int] == (j as int, h as int) ==> vtree_ok(v, lx, lp, d),
    ensures
        vtree_ok(v, lx, lp, j) || exists|j2: nat, f: nat| #[trigger] vfail_at(v, lx, lp, j2, f),
    decreases lx.len() - j, lx[j as int].len() - h, lx.len() - c,
{
    if h + 1 >= lx[j as int].len() {
        assert forall|k: nat| #![trigger viter(lx, j, k)] viter(lx, j, k) implies vchecks(v, lx, lp, j, k) && forall|d: nat|
            #![trigger lp[d as int]]
            j < d < lx.len() && lp[d as int] == (j as int, k as int) ==> vtree_ok(
                v,
                lx,
                lp,
                d,
            ) by {
            assert(vchecks(v, lx, lp, j, k) && vkids_ok(v, lx, lp, j, k));
        }
    } else if c >= lx.len() {
        assert(vkids_ok(v, lx, lp, j, h));
        if vchecks(v, lx, lp, j, h) {
            assert forall|k: nat| k < h + 1 && viter(lx, j, k) implies #[trigger] vchecks(
                v,
                lx,
                lp,
                j,
                k,
            ) && vkids_ok(v, lx, lp, j, k) by {
                if k < h {
                    assert(vchecks(v, lx, lp, j, k) && vkids_ok(v, lx, lp, j, k));
                }
            }
            lemma_vtree_from(v, lx, lp, j, h + 1, j + 1);
        } else {
            lemma_vfail_here(v, lx, lp, j, h);
        }
    } else if lp[c as int] == (j as int, h as int) {
        lemma_vctx_kid(v, lx, lp, j, h, c);
        lemma_vtree_from(v, lx, lp, c, 0, c + 1);
        if vtree_ok(v, lx, lp, c) {
            lemma_vtree_from(v, lx, lp, j, h, c + 1);
        }
    } else {
        lemma_vtree_from(v, lx, lp, j, h, c + 1);
    }
}

/// An execution inside iteration `h` of `j`, after the ones before it there pass: a path reaches
/// its start with the run's values.
proof fn lemma_vctx_kid(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, j: nat, h: nat, c: nat)
    requires
        vrun_ok(v, lx, lp),
        vlp_ok(lx, lp),
        j < c < lx.len(),
        h + 1 < lx[j as int].len(),
        lp[c as int] == (j as int, h as int),
        vctx(v, lx, lp, j),
        forall|k: nat|
            #![trigger vchecks(v, lx, lp, j, k)] #![trigger vkids_ok(v, lx, lp, j, k)]
            k < h && viter(lx, j, k) ==> vchecks(v, lx, lp, j, k) && vkids_ok(
                v,
                lx,
                lp,
                j,
                k,
            ),
        forall|d: nat|
            #![trigger lp[d as int]]
            j < d < c && lp[d as int] == (j as int, h as int) ==> vtree_ok(v, lx, lp, d),
    ensures
        vctx(v, lx, lp, c),
{
    if h >= 1 {
        assert forall|k: nat| #![trigger vchecks(v, lx, lp, j, k)] #![trigger vkids_ok(v, lx, lp, j, k)] k < h implies vchecks(v, lx, lp, j, k) && vkids_ok(
            v,
            lx,
            lp,
            j,
            k,
        ) by {
            assert(viter(lx, j, k));
        }
        lemma_vhead_upto(v, lx, lp, j, h);
        assert(viter(lx, j, 0));
        assert(vkids_ok(v, lx, lp, j, 0));
    }
    assert(vthrough(v, lx, lp, j, h));
    assert forall|d: nat| #![trigger lp[d as int]] d < c && lp[d as int] == lp[c as int] implies vtree_ok(v, lx, lp, d) by {
        assert(lp[d as int].0 < d);
    }
}

/// Iteration `h` of `j` fails its own checks, after the iterations before it and the executions
/// inside it pass: a check fails on a path that reaches it.
proof fn lemma_vfail_here(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, j: nat, h: nat)
    requires
        vrun_ok(v, lx, lp),
        vlp_ok(lx, lp),
        j < lx.len(),
        h + 1 < lx[j as int].len(),
        vctx(v, lx, lp, j),
        forall|k: nat|
            #![trigger vchecks(v, lx, lp, j, k)] #![trigger vkids_ok(v, lx, lp, j, k)]
            k < h && viter(lx, j, k) ==> vchecks(v, lx, lp, j, k) && vkids_ok(
                v,
                lx,
                lp,
                j,
                k,
            ),
        vkids_ok(v, lx, lp, j, h),
        !vchecks(v, lx, lp, j, h),
    ensures
        exists|j2: nat, f: nat| #[trigger] vfail_at(v, lx, lp, j2, f),
{
    assert forall|k: nat| #![trigger vchecks(v, lx, lp, j, k)] #![trigger vkids_ok(v, lx, lp, j, k)] k < h implies vchecks(v, lx, lp, j, k) && vkids_ok(
        v,
        lx,
        lp,
        j,
        k,
    ) by {
        assert(viter(lx, j, k));
    }
    if h >= 1 {
        lemma_vhead_upto(v, lx, lp, j, h);
        assert(vkids_ok(v, lx, lp, j, 0)) by {
            assert(viter(lx, j, 0));
        }
        assert(vfail_reach(v, lx, lp, j, h));
    } else if !vbody_ok(v, lx, lp, j, 0) || !(v.inv)(j, (v.at)(j, 0)) {
        assert(vfail_reach(v, lx, lp, j, 0));
    } else {
        lemma_vhead_upto(v, lx, lp, j, 0);
        assert(vfail_reach(v, lx, lp, j, 0));
    }
    assert(vfail_at(v, lx, lp, j, h));
}

/// The executions at the top, from `c` on, after those before `c` pass: all pass CBMC's checks, or
/// a check fails on a path that reaches it.
proof fn lemma_vtop_from(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, c: nat)
    requires
        vrun_ok(v, lx, lp),
        vlp_ok(lx, lp),
        c <= lx.len(),
        forall|d: nat|
            #![trigger lp[d as int]]
            d < c && lp[d as int].0 < 0 ==> vtree_ok(v, lx, lp, d),
    ensures
        (forall|d: nat|
            #![trigger lp[d as int]]
            d < lx.len() && lp[d as int].0 < 0 ==> vtree_ok(v, lx, lp, d)) || exists|
            j2: nat,
            f: nat,
        | #[trigger] vfail_at(v, lx, lp, j2, f),
    decreases lx.len() - c,
{
    if c < lx.len() {
        if lp[c as int].0 < 0 {
            assert(vctx(v, lx, lp, c)) by {
                assert forall|d: nat| #![trigger lp[d as int]] d < c && lp[d as int] == lp[c as int] implies vtree_ok(
                    v,
                    lx,
                    lp,
                    d,
                ) by {
                    assert(lp[d as int].0 < 0);
                }
            }
            lemma_vtree_from(v, lx, lp, c, 0, c + 1);
            if vtree_ok(v, lx, lp, c) {
                lemma_vtop_from(v, lx, lp, c + 1);
            }
        } else {
            lemma_vtop_from(v, lx, lp, c + 1);
        }
    }
}

/// When the executions at the top pass CBMC's checks, so does every execution, inside the one it
/// is in.
proof fn lemma_vtree_all(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, j: nat)
    requires
        vrun_ok(v, lx, lp),
        vlp_ok(lx, lp),
        j < lx.len(),
        forall|d: nat|
            #![trigger lp[d as int]]
            d < lx.len() && lp[d as int].0 < 0 ==> vtree_ok(v, lx, lp, d),
    ensures
        vtree_ok(v, lx, lp, j),
    decreases j,
{
    if lp[j as int].0 >= 0 {
        let i = lp[j as int].0 as nat;
        let h = lp[j as int].1 as nat;
        lemma_vtree_all(v, lx, lp, i);
        assert(viter(lx, i, h));
        assert(lp[j as int] == (i as int, h as int));
    }
}

/// When every execution passes CBMC's checks, a path reaches the start of each with the run's
/// values.
proof fn lemma_vctx_all(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, j: nat)
    requires
        vrun_ok(v, lx, lp),
        vlp_ok(lx, lp),
        j < lx.len(),
        forall|d: nat| d < lx.len() ==> #[trigger] vtree_ok(v, lx, lp, d),
    ensures
        vctx(v, lx, lp, j),
    decreases j,
{
    assert forall|d: nat| d < j && #[trigger] lp[d as int] == lp[j as int] implies vtree_ok(
        v,
        lx,
        lp,
        d,
    ) by {
        assert(vtree_ok(v, lx, lp, d));
    }
    if 0 <= lp[j as int].0 < j {
        let i = lp[j as int].0 as nat;
        let h = lp[j as int].1 as nat;
        lemma_vctx_all(v, lx, lp, i);
        if h >= 1 {
            assert(vtree_ok(v, lx, lp, i));
            lemma_vtree_heads(v, lx, lp, i);
            assert(vhead_ok(v, i, h));
            assert(vkids_ok(v, lx, lp, i, 0));
        }
        assert(vthrough(v, lx, lp, i, h));
    }
}

/// Nested loops and loops in callees: for the run's loop executions, either the havoc can give
/// the run's values at every head the check uses, every execution passing CBMC's checks and its
/// start reached with the run's values (`vexec_ok`), or one of CBMC's checks fails on a path that
/// reaches it (`vfail_at`).
pub proof fn lemma_vnested(v: VRun, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>)
    requires
        vrun_ok(v, lx, lp),
        vlp_ok(lx, lp),
    ensures
        (forall|j: nat| j < lx.len() ==> #[trigger] vexec_ok(v, lx, lp, j)) || exists|
            j: nat,
            f: nat,
        | #[trigger] vfail_at(v, lx, lp, j, f),
{
    lemma_vtop_from(v, lx, lp, 0);
    if forall|d: nat|
        #![trigger lp[d as int]]
        d < lx.len() && lp[d as int].0 < 0 ==> vtree_ok(v, lx, lp, d) {
        assert forall|d: nat| d < lx.len() implies #[trigger] vtree_ok(v, lx, lp, d) by {
            lemma_vtree_all(v, lx, lp, d);
        }
        assert forall|j: nat| j < lx.len() implies #[trigger] vexec_ok(v, lx, lp, j) by {
            lemma_vctx_all(v, lx, lp, j);
            if 2 <= lx[j as int].len() {
                lemma_vtree_heads(v, lx, lp, j);
            }
        }
    }
}

// =============================================================================================
// End to end: theorem 30 with the checked iteration's values
// =============================================================================================

/// The places of theorem 30's loop executions are those the model takes.
pub proof fn lemma_vlp_of_lx(evs: Seq<TEv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>)
    requires
        lx_ok(evs, lx, lp),
    ensures
        vlp_ok(lx, lp),
{
}

/// Theorem 31: theorem 30 with the checked iteration's values. For a run that breaks Tree Borrows
/// at its last event, with theorem 30's hypotheses on its loop executions `lx`, and for the
/// program's values around them (`v`): some instance reports at `m` (theorem 19), and some path
/// of the check as CBMC runs it reports, whatever pointers the paths reset after the first loop
/// head (theorem 30's conclusion); and either the havoc can give that path the run's values at
/// every head it uses, from starts it reaches with the run's values (`vexec_ok`), so it is a path
/// of CBMC's program, or one of CBMC's checks of the loop contracts fails on a path of that
/// program (`vfail_at`). Either way Kani reports.
pub proof fn theorem_kcontract_vals(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>, v: VRun)
    requires
        xinit(d0),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
        lx_ok(evs, lx, lp),
        forall|i: int| 0 <= i < lx.len() ==> #[trigger] cloop(evs, lx[i]),
        forall|i: nat, q: int|
            i < lx.len() && 0 <= q < us(i).len() ==> (#[trigger] us(i)[q]).0 < tree_run(evs.take(
                lx[i as int][0] as int))->Ok_0.count,
        vrun_ok(v, lx, lp),
    ensures
        exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
            #[trigger] xreport(ch, evs, tr, codes, m, d0) && forall|rho: spec_fn(nat) -> bool|
                crho0(lx, rho) ==> #[trigger] ccatch_i(evs, tr, lx, lp, rts, us, cchk_i(ch, evs,
                    tr, cb0(lx, m), m), d0, rho),
        (forall|j: nat| j < lx.len() ==> #[trigger] vexec_ok(v, lx, lp, j)) || exists|
            j: nat,
            f: nat,
        | #[trigger] vfail_at(v, lx, lp, j, f),
{
    theorem_kcontract_int(evs, d0, lx, lp, rts, us);
    lemma_vlp_of_lx(evs, lx, lp);
    lemma_vnested(v, lx, lp);
}

/// Theorem 31 with the frame model (theorem 30's `theorem_kcontract_int_frames`).
pub proof fn theorem_kcontract_vals_frames(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>, fs: Seq<Frame>, kf: spec_fn(nat) -> int, v: VRun)
    requires
        xinit(d0),
        frames_ok(evs, fs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
        lx_ok(evs, lx, lp),
        forall|i: int|
            0 <= i < lx.len() ==> #[trigger] fheads(fs, kf(i as nat), lx[i]) && lx[i][lx[i].len()
                - 1] < evs.len(),
        forall|i: nat, q: int|
            i < lx.len() && 0 <= q < us(i).len() ==> (#[trigger] us(i)[q]).0 < tree_run(evs.take(
                lx[i as int][0] as int))->Ok_0.count,
        vrun_ok(v, lx, lp),
    ensures
        exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
            #[trigger] xreport(ch, evs, tr, codes, m, d0) && forall|rho: spec_fn(nat) -> bool|
                crho0(lx, rho) ==> #[trigger] ccatch_i(evs, tr, lx, lp, rts, us, cchk_i(ch, evs,
                    tr, cb0(lx, m), m), d0, rho),
        (forall|j: nat| j < lx.len() ==> #[trigger] vexec_ok(v, lx, lp, j)) || exists|
            j: nat,
            f: nat,
        | #[trigger] vfail_at(v, lx, lp, j, f),
{
    theorem_kcontract_int_frames(evs, d0, lx, lp, rts, us, fs, kf);
    lemma_vlp_of_lx(evs, lx, lp);
    lemma_vnested(v, lx, lp);
}

} // verus!
