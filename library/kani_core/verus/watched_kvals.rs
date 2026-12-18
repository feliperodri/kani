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
//! (`vchecks`).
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

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::watched_kloopsr::lx_ok;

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
    /// The loop's invariant, on the program's values.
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

} // verus!
