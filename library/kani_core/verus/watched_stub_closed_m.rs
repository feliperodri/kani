// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The escape bit at a call inside a footprint proof, relative to the proof's own frames.
//!
//! Inside the proof of a recursive function, the frames that are alive at the inner call (the
//! generated harness, the contract's closure, the frame of the function that dispatches to it)
//! hold pointers into `X` in their own address-taken locals: the closure's environment holds the
//! call's arguments. The escape bit of `watched_stub_closed.rs` is then set at every inner call,
//! although the body of the inner call cannot reach those locals when nothing it can reach
//! points into them. This file proves the escape bit's conclusion relative to a set `M` of
//! allocations that the run marks (those locals). Kani's run keeps three bits: the escape bit,
//! set by a store of a pointer into `X` outside `M`; the machinery bit, set by one inside `M`;
//! and the reach bit, set by a store of a pointer into `M` outside `M`, by a conversion of such a
//! pointer into an integer, and by a stub's call with a pointer into `M` among its arguments.
//!
//! `theorem_stubs_escape_m`: where the escape and reach bits are clear and no argument of the
//! call points into `M`, the premises of `theorem_closed_list_live` hold with `M` among the
//! allocations that the body cannot reach, so the body's pointers into `X` derive from the call's
//! (`theorem_stubs_closed_m`). `theorem_stubs_escape_m_outer`: where the escape and machinery bits
//! are clear, they hold as in `theorem_stubs_escape`, whatever the reach bit. A marked local's
//! end (its storage end, or its frame's return) unmarks it and ends its locations, which a run
//! without undefined behavior does not access again. A store of a value that names no allocation
//! sets none of the bits (`lemma_havoc_store_m`): an integer the harness chose, such as the bytes
//! of the generated harness's buffer, carries no provenance.

#![allow(unused_imports)]

use crate::watched_stub_closed::*;
use vstd::prelude::*;

verus! {

/// The harness's state (`HState`) with the allocations that the run marked (`m`), the machinery
/// bit (`escm`: a pointer into `x` was stored in a marked allocation) and the reach bit (`reach`:
/// a pointer into a marked allocation was stored outside them, converted into an integer, or
/// passed to a stub), as Kani's run computes them along the same code.
pub struct MState {
    pub h: HState,
    pub m: ISet<nat>,
    pub escm: bool,
    pub reach: bool,
}

/// An item of the harness's run.
pub enum MItem {
    /// A statement of the harness's code.
    Code(PStmt),
    /// A new allocation that the run marks: a local of the proof's own frames, at its storage
    /// start, or at its frame's entry for a parameter.
    Mark { dst: nat },
    /// The end of a marked allocation (its storage end, or its frame's return): the run unmarks
    /// it, and its locations end.
    Unmark { a: nat },
    /// A call that Kani's run replaces by its stub, as `HItem::Call`.
    Call { args: Seq<nat>, body: Seq<PStmt>, res: nat, dst: nat, tb: nat },
}

/// `v` names an allocation of `m`.
pub open spec fn names_m(v: ISet<nat>, m: ISet<nat>) -> bool {
    exists|a: nat| #[trigger] v.contains(a) && m.contains(a)
}

/// Some argument of the call names an allocation of `m`: a pointer of the call points into a
/// marked allocation.
pub open spec fn margs_m(h: HState, args: Seq<nat>, m: ISet<nat>) -> bool {
    exists|i: int, a: nat|
        0 <= i < args.len() && #[trigger] hget(h.vars, args[i]).contains(a) && m.contains(a)
}

/// The allocations that a call's body cannot reach: the earlier bodies' (`dead`) and the marked
/// ones.
pub open spec fn mdead(s: MState) -> ISet<nat> {
    ISet::new(|a: nat| s.h.dead.contains(a) || s.m.contains(a))
}

/// A statement of the harness's code (`hcode`). A store of a value that names `x` sets the escape
/// bit outside the marked allocations and the machinery bit inside them; a store of a value that
/// names a marked allocation outside them, and a conversion of one into an integer, set the reach
/// bit.
pub open spec fn mcode(s: MState, st: PStmt, ga: spec_fn(nat) -> nat, x: nat) -> Option<MState> {
    match hcode(s.h, st, ga, x) {
        Some(h1) => match st {
            PStmt::Store { ptr, at, src } => {
                let v = hget(s.h.vars, src);
                let inm = s.m.contains(at.alloc);
                Some(
                    MState {
                        h: HState { esc: s.h.esc || (v.contains(x) && !inm), ..h1 },
                        m: s.m,
                        escm: s.escm || (v.contains(x) && inm),
                        reach: s.reach || (names_m(v, s.m) && !inm),
                    },
                )
            },
            PStmt::ToInt { src, .. } => Some(
                MState { h: h1, reach: s.reach || names_m(hget(s.h.vars, src), s.m), ..s },
            ),
            _ => Some(MState { h: h1, ..s }),
        },
        None => None,
    }
}

/// A marked allocation.
pub open spec fn mmark(s: MState, dst: nat) -> MState {
    MState {
        h: HState {
            vars: s.h.vars.insert(dst, ISet::empty().insert(s.h.next)),
            next: s.h.next + 1,
            ..s.h
        },
        m: s.m.insert(s.h.next),
        ..s
    }
}

/// The end of a marked allocation: unmarked, its locations gone. An allocation the run did not
/// mark is left as it is (the end of an unmarked local is not modelled: its locations stay).
pub open spec fn munmark(s: MState, a: nat) -> MState {
    if s.m.contains(a) {
        MState {
            h: HState {
                mem: IMap::new(
                    |l: Loc| s.h.mem.dom().contains(l) && l.alloc != a,
                    |l: Loc| s.h.mem[l],
                ),
                ..s.h
            },
            m: s.m.remove(a),
            ..s
        }
    } else {
        s
    }
}

/// A call that Kani's run replaces by its stub (`hcall`); a pointer of the call into a marked
/// allocation sets the reach bit.
pub open spec fn mcall(s: MState, args: Seq<nat>, body: Seq<PStmt>, res: nat, dst: nat, tb: nat,
    ga: spec_fn(nat) -> nat, x: nat) -> Option<MState> {
    match hcall(s.h, args, body, res, dst, tb, ga, x) {
        Some(h1) => Some(MState { h: h1, reach: s.reach || margs_m(s.h, args, s.m), ..s }),
        None => None,
    }
}

pub open spec fn mitem(s: MState, it: MItem, ga: spec_fn(nat) -> nat, x: nat) -> Option<MState> {
    match it {
        MItem::Code(st) => mcode(s, st, ga, x),
        MItem::Mark { dst } => Some(mmark(s, dst)),
        MItem::Unmark { a } => Some(munmark(s, a)),
        MItem::Call { args, body, res, dst, tb } => mcall(s, args, body, res, dst, tb, ga, x),
    }
}

/// The hypothesis at an item: `hhavoc_ok` at a call.
pub open spec fn mhyp(s: MState, it: MItem, ga: spec_fn(nat) -> nat, x: nat) -> bool {
    match it {
        MItem::Call { args, body, res, dst, tb } => hhavoc_ok(s.h, args, body, res, tb, ga, x),
        _ => true,
    }
}

pub open spec fn mrun(s: MState, items: Seq<MItem>, ga: spec_fn(nat) -> nat, x: nat) -> Option<
    MState,
>
    decreases items.len(),
{
    if items.len() == 0 {
        Some(s)
    } else {
        match mitem(s, items[0], ga, x) {
            Some(s1) => mrun(s1, items.drop_first(), ga, x),
            None => None,
        }
    }
}

pub open spec fn mrun_hyp(s: MState, items: Seq<MItem>, ga: spec_fn(nat) -> nat, x: nat) -> bool
    decreases items.len(),
{
    if items.len() == 0 {
        true
    } else {
        mhyp(s, items[0], ga, x) && match mitem(s, items[0], ga, x) {
            Some(s1) => mrun_hyp(s1, items.drop_first(), ga, x),
            None => true,
        }
    }
}

/// The marked allocations exist, and none is a global.
pub open spec fn mwf(s: MState, ga: spec_fn(nat) -> nat) -> bool {
    &&& forall|a: nat| #[trigger] s.m.contains(a) ==> a < s.h.next
    &&& forall|g: nat| !s.m.contains(#[trigger] ga(g))
}

/// No location outside `dead` and the marked allocations names a marked allocation.
pub open spec fn mreach_ok(s: MState) -> bool {
    forall|l: Loc, a: nat|
        s.h.mem.dom().contains(l) && !s.h.dead.contains(l.alloc) && !s.m.contains(l.alloc)
            && #[trigger] s.h.mem[l].contains(a) ==> !s.m.contains(a)
}

/// Every location outside `dead` and the marked allocations that holds a pointer into `x` holds
/// the program's initial data.
pub open spec fn hv1m(s: MState, x: nat) -> bool {
    forall|l: Loc|
        s.h.mem.dom().contains(l) && !s.h.dead.contains(l.alloc) && !s.m.contains(l.alloc)
            && #[trigger] s.h.mem[l].contains(x) ==> s.h.idata.contains(l)
}

/// What the bits say: clear escape and machinery bits, `theorem_stubs_escape`'s invariant; clear
/// escape and reach bits, the same relative to the marked allocations.
pub open spec fn minv(s: MState, ga: spec_fn(nat) -> nat, x: nat) -> bool {
    &&& hwf(s.h, ga)
    &&& s.h.hb >= psize() ==> s.h.esc
    &&& mwf(s, ga)
    &&& s.h.esc || s.escm || (hdead_ok(s.h, ga) && hv1(s.h, x))
    &&& s.h.esc || s.reach || (hdead_ok(s.h, ga) && mreach_ok(s) && hv1m(s, x))
}

/// A statement of the harness's code keeps `hwf`, whatever the bits.
proof fn lemma_hcode_wf(h: HState, st: PStmt, ga: spec_fn(nat) -> nat, x: nat)
    requires
        hwf(h, ga),
        hcode(h, st, ga, x) is Some,
    ensures
        hwf(hcode(h, st, ga, x)->Some_0, ga),
        h.next <= hcode(h, st, ga, x)->Some_0.next,
{
    let h2 = HState { esc: true, ..h };
    assert(hwf(h2, ga));
    assert(hinv(h2, ga, x));
    lemma_hcode(h2, st, ga, x);
    let a = hcode(h, st, ga, x)->Some_0;
    let b = hcode(h2, st, ga, x)->Some_0;
    assert(a.vars == b.vars && a.mem == b.mem && a.next == b.next && a.idata == b.idata);
}

/// A statement of the harness's code keeps `hdead_ok`, whatever the bits.
proof fn lemma_hcode_dead(h: HState, st: PStmt, ga: spec_fn(nat) -> nat, x: nat)
    requires
        hwf(h, ga),
        hdead_ok(h, ga),
        hcode(h, st, ga, x) is Some,
    ensures
        hdead_ok(hcode(h, st, ga, x)->Some_0, ga),
{
    // `theorem_stubs_escape`'s invariant for an allocation that nothing names yet.
    let y = h.next;
    let h2 = HState { esc: false, hb: 0, ..h };
    assert(hwf(h2, ga));
    assert(hdead_ok(h2, ga));
    assert forall|l: Loc|
        h2.mem.dom().contains(l) && !h2.dead.contains(l.alloc) && #[trigger] h2.mem[l].contains(
            y,
        ) implies h2.idata.contains(l) by {
        assert(y < h.next);
    }
    assert(hinv(h2, ga, y));
    lemma_hcode(h2, st, ga, y);
    let a = hcode(h, st, ga, x)->Some_0;
    let b = hcode(h2, st, ga, y)->Some_0;
    match st {
        PStmt::Store { ptr, at, src } => {
            if h.vars.dom().contains(src) {
                if h.vars[src].contains(y) {
                    assert(y < h.next);
                }
            }
            assert(!hget(h2.vars, src).contains(y));
        },
        _ => {},
    }
    assert(!b.esc);
    assert(hdead_ok(b, ga));
    assert(a.vars == b.vars && a.mem == b.mem && a.next == b.next && a.dead == b.dead);
}

pub proof fn lemma_mcode(s: MState, st: PStmt, ga: spec_fn(nat) -> nat, x: nat)
    requires
        minv(s, ga, x),
        mcode(s, st, ga, x) is Some,
    ensures
        minv(mcode(s, st, ga, x)->Some_0, ga, x),
{
    let h1 = hcode(s.h, st, ga, x)->Some_0;
    let s1 = mcode(s, st, ga, x)->Some_0;
    lemma_hcode_wf(s.h, st, ga, x);
    assert(s1.h.vars == h1.vars && s1.h.mem == h1.mem && s1.h.next == h1.next && s1.h.idata
        == h1.idata && s1.h.dead == h1.dead && s1.h.hb == h1.hb && s1.m == s.m);
    assert(hwf(s1.h, ga));
    assert(mwf(s1, ga));
    if !s1.h.esc && !s1.escm {
        assert(hinv(s.h, ga, x));
        lemma_hcode(s.h, st, ga, x);
        match st {
            PStmt::Store { ptr, at, src } => {
                assert(!hget(s.h.vars, src).contains(x));
            },
            _ => {},
        }
        assert(!h1.esc);
        assert(hdead_ok(h1, ga) && hv1(h1, x));
        assert(hdead_ok(s1.h, ga));
        assert(hv1(s1.h, x));
    }
    if !s1.h.esc && !s1.reach {
        assert(!s.h.esc && !s.reach);
        lemma_hcode_dead(s.h, st, ga, x);
        assert(hdead_ok(s1.h, ga));
        match st {
            PStmt::Store { ptr, at, src } => {
                let v = hget(s.h.vars, src);
                assert forall|l: Loc, a: nat|
                    s1.h.mem.dom().contains(l) && !s1.h.dead.contains(l.alloc) && !s1.m.contains(
                        l.alloc,
                    ) && #[trigger] s1.h.mem[l].contains(a) implies !s1.m.contains(a) by {
                    if l == at {
                        if s.m.contains(a) {
                            assert(v.contains(a));
                            assert(names_m(v, s.m));
                        }
                    } else {
                        assert(s.h.mem.dom().contains(l));
                        assert(s.h.mem[l].contains(a));
                    }
                }
                assert forall|l: Loc|
                    s1.h.mem.dom().contains(l) && !s1.h.dead.contains(l.alloc) && !s1.m.contains(
                        l.alloc,
                    ) && #[trigger] s1.h.mem[l].contains(x) implies s1.h.idata.contains(l) by {
                    if l == at {
                        assert(v.contains(x));
                    } else {
                        assert(s.h.mem.dom().contains(l));
                        assert(s.h.mem[l].contains(x));
                    }
                }
                assert(mreach_ok(s1));
                assert(hv1m(s1, x));
            },
            _ => {
                assert(s1.h.mem == s.h.mem && s1.h.idata == s.h.idata && s1.h.dead == s.h.dead);
                assert(mreach_ok(s1));
                assert(hv1m(s1, x));
            },
        }
    }
}

/// A marked allocation keeps the invariant.
pub proof fn lemma_mmark(s: MState, dst: nat, ga: spec_fn(nat) -> nat, x: nat)
    requires
        minv(s, ga, x),
    ensures
        minv(mmark(s, dst), ga, x),
{
    let s1 = mmark(s, dst);
    let n = s.h.next;
    assert forall|v: nat, a: nat| s1.h.vars.dom().contains(v) && #[trigger] s1.h.vars[v].contains(
        a) implies a < s1.h.next by {
        if v != dst {
            assert(s.h.vars[v].contains(a));
        }
    }
    assert(hwf(s1.h, ga));
    assert(mwf(s1, ga)) by {
        assert forall|g: nat| !s1.m.contains(#[trigger] ga(g)) by {
            assert(ga(g) < n);
        }
    }
    if hdead_ok(s.h, ga) {
        assert forall|v: nat, a: nat| s1.h.vars.dom().contains(v) && #[trigger] s1.h.vars[v].contains(
            a) implies !s1.h.dead.contains(a) by {
            if v != dst {
                assert(s.h.vars[v].contains(a));
            } else {
                assert(a == n);
            }
        }
        assert(hdead_ok(s1.h, ga));
    }
    if !s.h.esc && !s.reach {
        assert forall|l: Loc, a: nat|
            s1.h.mem.dom().contains(l) && !s1.h.dead.contains(l.alloc) && !s1.m.contains(l.alloc)
                && #[trigger] s1.h.mem[l].contains(a) implies !s1.m.contains(a) by {
            assert(a < n);
        }
        assert(mreach_ok(s1));
        assert(hv1m(s1, x));
    }
    if !s.h.esc && !s.escm {
        assert(hv1(s1.h, x));
    }
}

pub proof fn lemma_munmark(s: MState, a: nat, ga: spec_fn(nat) -> nat, x: nat)
    requires
        minv(s, ga, x),
    ensures
        minv(munmark(s, a), ga, x),
{
    if s.m.contains(a) {
        let s1 = munmark(s, a);
        assert forall|l: Loc| #[trigger] s1.h.mem.dom().contains(l) implies s.h.mem.dom().contains(l)
            && s1.h.mem[l] == s.h.mem[l] && l.alloc != a by {}
        assert(hwf(s1.h, ga));
        assert(mwf(s1, ga));
        if hdead_ok(s.h, ga) {
            assert(hdead_ok(s1.h, ga));
        }
        if !s.h.esc && !s.escm {
            assert(hv1(s1.h, x));
        }
        if !s.h.esc && !s.reach {
            assert(mreach_ok(s1));
            assert(hv1m(s1, x));
        }
    }
}

/// A run of statements leaves alone the locations of allocations it cannot reach.
pub open spec fn pframe(s: PState, s1: PState, d: ISet<nat>) -> bool {
    forall|l: Loc| #[trigger]
        d.contains(l.alloc) ==> (s1.mem.dom().contains(l) == s.mem.dom().contains(l)) && (
        s.mem.dom().contains(l) ==> s1.mem[l] == s.mem[l])
}

proof fn lemma_pstep_frame(s: PState, st: PStmt, ga: spec_fn(nat) -> nat, d: ISet<nat>)
    requires
        plive(s, d),
        pstep(s, st, ga) is Some,
    ensures
        pframe(s, pstep(s, st, ga)->Some_0, d),
{
    match st {
        PStmt::Store { ptr, at, src } => {
            let p0 = choose|p0: Prov| #[trigger] vget(s.vars, ptr).contains(p0) && p0.alloc == at.alloc;
            assert(s.vars.dom().contains(ptr));
            assert(plive_prov(p0, d));
            assert(!d.contains(at.alloc));
        },
        _ => {},
    }
}

proof fn lemma_prun_frame(s: PState, ss: Seq<PStmt>, ga: spec_fn(nat) -> nat, d: ISet<nat>)
    requires
        plive(s, d),
        forall|a: nat| #[trigger] d.contains(a) ==> a < s.next,
        forall|g: nat| !d.contains(#[trigger] ga(g)),
        prun(s, ss, ga) is Some,
    ensures
        pframe(s, prun(s, ss, ga)->Some_0, d),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let s1 = pstep(s, ss[0], ga)->Some_0;
        lemma_pstep_frame(s, ss[0], ga, d);
        lemma_plive_step(s, ss[0], ga, d);
        lemma_prun_frame(s1, ss.drop_first(), ga, d);
        let sf = prun(s, ss, ga)->Some_0;
        assert(sf == prun(s1, ss.drop_first(), ga)->Some_0);
        assert forall|l: Loc| #[trigger] d.contains(l.alloc) implies (sf.mem.dom().contains(l)
            == s.mem.dom().contains(l)) && (s.mem.dom().contains(l) ==> sf.mem[l] == s.mem[l]) by {
            assert(d.contains(l.alloc));
        }
    }
}

pub proof fn lemma_mcall(s: MState, args: Seq<nat>, body: Seq<PStmt>, res: nat, dst: nat, tb: nat,
    ga: spec_fn(nat) -> nat, x: nat)
    requires
        minv(s, ga, x),
        hhavoc_ok(s.h, args, body, res, tb, ga, x),
        mcall(s, args, body, res, dst, tb, ga, x) is Some,
    ensures
        minv(mcall(s, args, body, res, dst, tb, ga, x)->Some_0, ga, x),
{
    let h = s.h;
    let a = hargs(h, args);
    let p0 = pinit(a, h.mem, h.next);
    let h1 = hcall(h, args, body, res, dst, tb, ga, x)->Some_0;
    let s1 = mcall(s, args, body, res, dst, tb, ga, x)->Some_0;
    let pf = prun(p0, body, ga)->Some_0;
    // `hwf`, whatever the bits: `lemma_hcall` with the escape bit set.
    let h2 = HState { esc: true, ..h };
    assert(hwf(h2, ga));
    assert(hinv(h2, ga, x));
    assert(hargs(h2, args) == a);
    assert(hhavoc_ok(h2, args, body, res, tb, ga, x));
    lemma_hcall(h2, args, body, res, dst, tb, ga, x);
    let b = hcall(h2, args, body, res, dst, tb, ga, x)->Some_0;
    assert(b.vars == h1.vars && b.mem == h1.mem && b.next == h1.next && b.idata == h1.idata);
    assert(hwf(h1, ga));
    assert(pctx_ok(a, h.mem, ga, h.next, ISet::empty())) by {
        assert forall|i: int, c: nat| 0 <= i < a.len() && #[trigger] a[i].contains(c) implies c
            < h.next by {
            assert(h.vars.dom().contains(args[i]));
        }
    }
    lemma_pinit(a, h.mem, ga, h.next);
    lemma_prun(p0, body, a, h.mem, ga, h.next);
    assert(h.next <= pf.next);
    assert(s1.h == h1);
    assert(mwf(s1, ga));
    if !s1.h.esc && !s1.escm {
        assert(hinv(h, ga, x));
        lemma_hcall(h, args, body, res, dst, tb, ga, x);
    }
    if !s1.h.esc && !s1.reach {
        assert(!h.esc && !s.reach && !margs_m(h, args, s.m));
        let d = mdead(s);
        assert(pdead_ok(a, h.mem, ga, h.next, d)) by {
            assert forall|i: int, c: nat| 0 <= i < a.len() && #[trigger] a[i].contains(c) implies !d.contains(
                c) by {
                assert(h.vars.dom().contains(args[i]));
                assert(hget(h.vars, args[i]).contains(c));
                if s.m.contains(c) {
                    assert(margs_m(h, args, s.m));
                }
            }
            assert forall|l: Loc, c: nat|
                h.mem.dom().contains(l) && !d.contains(l.alloc) && #[trigger] h.mem[l].contains(c)
                    implies !d.contains(c) by {}
            assert forall|g: nat| !d.contains(#[trigger] ga(g)) by {}
            assert forall|c: nat| #[trigger] d.contains(c) implies c < h.next by {}
        }
        lemma_plive_init(a, h.mem, ga, h.next, d);
        lemma_plive_run(p0, body, ga, d);
        if hxcap(h, args, ga, x) {
            // The body may hold a pointer into `x`, and the havocked bytes cannot hold a pointer:
            // the hypothesis. What memory outside the body's allocations holds after the call, it
            // held before; the result names nothing; the body's allocations are out of reach.
            assert(h.hb + tb < psize());
            assert forall|v: nat, c: nat| h1.vars.dom().contains(v) && #[trigger] h1.vars[v].contains(
                c) implies !h1.dead.contains(c) by {
                if v == dst {
                    assert(names(vget(pf.vars, res), c));
                } else {
                    assert(h.vars[v].contains(c));
                }
            }
            assert forall|l: Loc, c: nat|
                h1.mem.dom().contains(l) && !h1.dead.contains(l.alloc) && #[trigger] h1.mem[l].contains(
                    c,
                ) implies !h1.dead.contains(c) && (!s.m.contains(l.alloc) ==> !s.m.contains(c)) by {
                assert(lget(pf.mem, l) == pf.mem[l]);
                assert(names(lget(pf.mem, l), c));
                assert(hlget(h.mem, l).contains(c));
                assert(h.mem.dom().contains(l));
                assert(h.mem[l].contains(c));
            }
            assert forall|l: Loc|
                h1.mem.dom().contains(l) && !h1.dead.contains(l.alloc) && !s.m.contains(l.alloc)
                    && #[trigger] h1.mem[l].contains(x) implies h1.idata.contains(l) by {
                assert(lget(pf.mem, l) == pf.mem[l]);
                assert(names(lget(pf.mem, l), x));
                assert(hlget(h.mem, l).contains(x));
                assert(h.mem.dom().contains(l));
                assert(h.mem[l].contains(x));
                assert(h.idata.contains(l));
                assert forall|c: nat| #[trigger] hlget(h1.mem, l).contains(c) implies pglobal(c, ga) by {
                    assert(hlget(h1.mem, l) == h1.mem[l]);
                    assert(names(lget(pf.mem, l), c));
                    assert(hlget(h.mem, l).contains(c));
                    assert(h.mem[l].contains(c));
                }
            }
            assert(hdead_ok(s1.h, ga));
            assert(mreach_ok(s1));
            assert(hv1m(s1, x));
        } else {
            // Nothing in the body's run names `x`, `dead` or a marked allocation: no argument
            // does, no location of memory it can reach did, and it writes no marked allocation.
            lemma_prun_frame(p0, body, ga, d);
            assert forall|v: nat, c: nat| h1.vars.dom().contains(v) && #[trigger] h1.vars[v].contains(
                c) implies !h1.dead.contains(c) by {
                if v == dst {
                    let p = choose|p: Prov| #[trigger] vget(pf.vars, res).contains(p) && p.alloc == c;
                    assert(pf.vars.dom().contains(res));
                    assert(plive_prov(p, d));
                } else {
                    assert(h.vars[v].contains(c));
                }
            }
            assert forall|l: Loc, c: nat|
                h1.mem.dom().contains(l) && !h1.dead.contains(l.alloc) && #[trigger] h1.mem[l].contains(
                    c,
                ) implies !h1.dead.contains(c) && (!s.m.contains(l.alloc) ==> !s.m.contains(c)) by {
                let p = choose|p: Prov| #[trigger] pf.mem[l].contains(p) && p.alloc == c;
                if s.m.contains(l.alloc) {
                    assert(d.contains(l.alloc));
                    assert(p0.mem.dom().contains(l));
                    assert(pf.mem[l] == p0.mem[l]);
                    assert(h.mem[l].contains(c));
                } else {
                    assert(!d.contains(l.alloc));
                    assert(plive_prov(p, d));
                }
            }
            assert forall|l: Loc|
                h1.mem.dom().contains(l) && !h1.dead.contains(l.alloc) && !s.m.contains(l.alloc)
                    && #[trigger] h1.mem[l].contains(x) implies h1.idata.contains(l) by {
                let p = choose|p: Prov| #[trigger] pf.mem[l].contains(p) && p.alloc == x;
                assert(!d.contains(l.alloc));
                assert(pallowed(p, a, h.mem, ga, h.next, pf.next));
                assert(plive_prov(p, d));
                match p.origin {
                    Origin::Arg(i) => {
                        assert(hget(h.vars, args[i as int]).contains(x));
                    },
                    Origin::Stored(l0) => {
                        assert(h.mem[l0].contains(x));
                        assert(!d.contains(l0.alloc));
                        assert(h.idata.contains(l0));
                    },
                    Origin::Global(g) => {
                        assert(ga(g) == x);
                    },
                    Origin::Fresh(n) => {},
                }
            }
            assert(hdead_ok(s1.h, ga));
            assert(mreach_ok(s1));
            assert(hv1m(s1, x));
        }
    }
}

proof fn lemma_mrun(s: MState, items: Seq<MItem>, ga: spec_fn(nat) -> nat, x: nat)
    requires
        minv(s, ga, x),
        mrun_hyp(s, items, ga, x),
        mrun(s, items, ga, x) is Some,
    ensures
        minv(mrun(s, items, ga, x)->Some_0, ga, x),
    decreases items.len(),
{
    if items.len() > 0 {
        match items[0] {
            MItem::Code(st) => lemma_mcode(s, st, ga, x),
            MItem::Mark { dst } => lemma_mmark(s, dst, ga, x),
            MItem::Unmark { a } => lemma_munmark(s, a, ga, x),
            MItem::Call { args, body, res, dst, tb } => lemma_mcall(
                s,
                args,
                body,
                res,
                dst,
                tb,
                ga,
                x,
            ),
        }
        lemma_mrun(mitem(s, items[0], ga, x)->Some_0, items.drop_first(), ga, x);
    }
}

/// The harness's start: `hstart_ok`, nothing marked, the machinery and reach bits clear.
pub open spec fn mstart_ok(s: MState, ga: spec_fn(nat) -> nat) -> bool {
    &&& hstart_ok(s.h, ga)
    &&& forall|a: nat| !(#[trigger] s.m.contains(a))
    &&& !s.escm
    &&& !s.reach
}

proof fn lemma_mstart(s: MState, ga: spec_fn(nat) -> nat, x: nat)
    requires
        mstart_ok(s, ga),
    ensures
        minv(s, ga, x),
{
    assert(hdead_ok(s.h, ga));
    assert(hv1(s.h, x));
    assert(mreach_ok(s));
    assert(hv1m(s, x));
}

/// **The escape bit at a call inside a proof.** In a run of the harness from its start, with the
/// hypothesis on the bodies, at a call where Kani's escape and reach bits are clear and no pointer
/// of the call points into a marked allocation, the real program meets the premises of
/// `theorem_closed_list_live` other than the static bit's, with the marked allocations among the
/// ones out of reach (`mdead`): what the marked allocations hold (the proof's own frames' copies
/// of the arguments) the body cannot load.
pub proof fn theorem_stubs_escape_m(s0: MState, items: Seq<MItem>, s: MState, args: Seq<nat>,
    ga: spec_fn(nat) -> nat, x: nat)
    requires
        mstart_ok(s0, ga),
        mrun_hyp(s0, items, ga, x),
        mrun(s0, items, ga, x) == Some(s),
        !s.h.esc,
        !s.reach,
        !margs_m(s.h, args, s.m),
    ensures
        pctx_ok(hargs(s.h, args), s.h.mem, ga, s.h.next, s.h.idata),
        pdead_ok(hargs(s.h, args), s.h.mem, ga, s.h.next, mdead(s)),
        forall|l: Loc|
            s.h.mem.dom().contains(l) && !mdead(s).contains(l.alloc) && #[trigger] s.h.mem[l].contains(
                x,
            ) ==> s.h.idata.contains(l),
{
    lemma_mstart(s0, ga, x);
    lemma_mrun(s0, items, ga, x);
    let a = hargs(s.h, args);
    let d = mdead(s);
    assert forall|i: int, c: nat| 0 <= i < a.len() && #[trigger] a[i].contains(c) implies c
        < s.h.next && !d.contains(c) by {
        assert(s.h.vars.dom().contains(args[i]));
        assert(hget(s.h.vars, args[i]).contains(c));
        if s.m.contains(c) {
            assert(margs_m(s.h, args, s.m));
        }
    }
    assert forall|l: Loc, c: nat|
        s.h.mem.dom().contains(l) && !d.contains(l.alloc) && #[trigger] s.h.mem[l].contains(c)
            implies !d.contains(c) by {}
}

/// The other gates: where the escape and machinery bits are clear, `theorem_stubs_escape`'s
/// conclusion holds, whatever the reach bit.
pub proof fn theorem_stubs_escape_m_outer(s0: MState, items: Seq<MItem>, s: MState,
    args: Seq<nat>, ga: spec_fn(nat) -> nat, x: nat)
    requires
        mstart_ok(s0, ga),
        mrun_hyp(s0, items, ga, x),
        mrun(s0, items, ga, x) == Some(s),
        !s.h.esc,
        !s.escm,
    ensures
        pctx_ok(hargs(s.h, args), s.h.mem, ga, s.h.next, s.h.idata),
        pdead_ok(hargs(s.h, args), s.h.mem, ga, s.h.next, s.h.dead),
        forall|l: Loc|
            s.h.mem.dom().contains(l) && !s.h.dead.contains(l.alloc) && #[trigger] s.h.mem[l].contains(
                x,
            ) ==> s.h.idata.contains(l),
{
    lemma_mstart(s0, ga, x);
    lemma_mrun(s0, items, ga, x);
    let a = hargs(s.h, args);
    assert forall|i: int, c: nat| 0 <= i < a.len() && #[trigger] a[i].contains(c) implies c
        < s.h.next && !s.h.dead.contains(c) by {
        assert(s.h.vars.dom().contains(args[i]));
    }
}

/// **The closed list at a call inside a proof.** At a call where Kani's escape and reach bits are
/// clear, no pointer of the call points into a marked allocation, and the static bit's check
/// passes, every pointer into `x` that the body holds, in its variables and in the memory it can
/// reach, derives from the call's arguments that point into `x`; or `x` is a global that no
/// argument points into, and they derive from its name and the program's initial data.
pub proof fn theorem_stubs_closed_m(s0: MState, items: Seq<MItem>, s: MState, args: Seq<nat>,
    body: Seq<PStmt>, ga: spec_fn(nat) -> nat, x: nat)
    requires
        mstart_ok(s0, ga),
        mrun_hyp(s0, items, ga, x),
        mrun(s0, items, ga, x) == Some(s),
        !s.h.esc,
        !s.reach,
        !margs_m(s.h, args, s.m),
        x < s.h.next,
        pglobal(x, ga) ==> pno_arg(x, hargs(s.h, args)),
        prun(pinit(hargs(s.h, args), s.h.mem, s.h.next), body, ga) is Some,
    ensures
        forall|p: Prov| #[trigger]
            plive_holds(prun(pinit(hargs(s.h, args), s.h.mem, s.h.next), body, ga)->Some_0, p, mdead(s))
                && p.alloc == x ==> {
                ||| !pglobal(x, ga) && pfrom_arg(p, x, hargs(s.h, args))
                ||| pglobal(x, ga) && pno_arg(x, hargs(s.h, args)) && pfrom_program(p, x, ga, s.h.idata)
            },
{
    theorem_stubs_escape_m(s0, items, s, args, ga, x);
    theorem_closed_list_live(hargs(s.h, args), s.h.mem, ga, s.h.next, s.h.idata, x, body, mdead(s));
}

/// **The generated harness's havoc of its buffer.** A store of a value that names no allocation
/// (bytes the harness chose, which carry no provenance) sets none of the three bits: Kani's run
/// that sets none there computes the bits of this model.
pub proof fn lemma_havoc_store_m(s: MState, ptr: nat, at: Loc, src: nat, ga: spec_fn(nat) -> nat,
    x: nat)
    requires
        forall|a: nat| !(#[trigger] hget(s.h.vars, src).contains(a)),
        mcode(s, PStmt::Store { ptr, at, src }, ga, x) is Some,
    ensures
        mcode(s, PStmt::Store { ptr, at, src }, ga, x)->Some_0.h.esc == s.h.esc,
        mcode(s, PStmt::Store { ptr, at, src }, ga, x)->Some_0.escm == s.escm,
        mcode(s, PStmt::Store { ptr, at, src }, ga, x)->Some_0.reach == s.reach,
{
    assert(!names_m(hget(s.h.vars, src), s.m));
}

} // verus!
