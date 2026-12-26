// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! What a footprint function's body can observe of the tracked allocation `X`: the pointers into
//! `X` that a run of the body can hold. The stub theorem takes the placement of the call's
//! pointers into `X` as given (the placement the proof covered); this file proves, in a model of
//! values with provenance that knows nothing of Tree Borrows, that in the fragment the body has no
//! other pointers into `X`.
//!
//! A value carries the provenance of the pointers it was made from: a pointer one, bytes copied
//! from several pointers some of theirs, an integer none. Each provenance is labelled with its
//! origin (`Origin`): an argument of the call, a value stored in memory when the call starts, the
//! name of a global, or an allocation the body made. The labels are bookkeeping: no step reads
//! them. The body's statements (`PStmt`) are any computation on values whose result carries some
//! of its inputs' provenance (pointer arithmetic, casts between pointer types, copies of bytes,
//! assembling a value from bytes), casts to integers (no provenance), loads and stores through a
//! pointer into the allocation it names, the address of a global (a static, a thread-local, a
//! promoted constant, a literal), and allocation. A call runs the callee's statements. The
//! fragment's exclusions are the statements this model does not have: a pointer made from an
//! integer, foreign code and inline assembly, another thread's stores, and a value havoc that
//! produces provenance.
//!
//! `theorem_closed_list`: at every point of a run, a pointer into `X` (an allocation that exists
//! when the call starts) derives from an argument of the call that points into `X`, from a value
//! in memory when the call starts that points into `X`, or from the name of `X` if `X` is a
//! global. `theorem_closed_list_counted`: when no pointer into `X` was stored in memory since the
//! program started (the escape bit's condition: what memory holds of `X` at the call is the
//! program's initial data, which names only globals), and no argument points into `X` if `X` is
//! a global (the static bit's condition), the body's pointers into `X` derive from the call's
//! argument pointers into `X`, which the placement check counts; or `X` is a global that no
//! argument points into, and they derive from its name and the program's initial data, which
//! every run of the proof has too.

#![allow(unused_imports)]

use vstd::prelude::*;

verus! {

/// A location of memory: an allocation and an offset in it.
pub struct Loc {
    pub alloc: nat,
    pub off: int,
}

/// Where a provenance came from: argument `i` of the call; the value at location `l` of memory
/// when the call starts; the name of global `g`; the allocation the body made with id `n`.
pub enum Origin {
    Arg(nat),
    Stored(Loc),
    Global(nat),
    Fresh(nat),
}

/// One provenance a value carries: the allocation it names, and its origin.
pub struct Prov {
    pub alloc: nat,
    pub origin: Origin,
}

/// The provenance a value carries.
pub type PVal = ISet<Prov>;

/// The body's state: its variables (locals and temporaries), the memory it can reach through
/// pointers, and the id of its next allocation.
pub struct PState {
    pub vars: IMap<nat, PVal>,
    pub mem: IMap<Loc, PVal>,
    pub next: nat,
}

/// A statement of the body.
pub enum PStmt {
    /// Any computation on the values of `srcs` whose result carries some of their provenance
    /// (`keep`): pointer arithmetic, casts between pointer types, copies of bytes, a value
    /// assembled from bytes, integer arithmetic (on values without provenance).
    Op { dst: nat, srcs: Seq<nat>, keep: ISet<Prov> },
    /// A cast of a value to an integer, or its bytes read as an integer: no provenance.
    ToInt { dst: nat, src: nat },
    /// A load of the value at `at` through the pointer in `ptr`, which must name `at`'s
    /// allocation.
    Load { dst: nat, ptr: nat, at: Loc },
    /// A store of `src`'s value at `at` through the pointer in `ptr`, which must name `at`'s
    /// allocation.
    Store { ptr: nat, at: Loc, src: nat },
    /// The address of global `g`: a static, a thread-local, a promoted constant or a literal.
    Global { dst: nat, g: nat },
    /// A new allocation (a `Box`, an address-taken local of the body).
    Alloc { dst: nat },
}

pub open spec fn vget(m: IMap<nat, PVal>, v: nat) -> PVal {
    if m.dom().contains(v) { m[v] } else { ISet::empty() }
}

pub open spec fn lget(m: IMap<Loc, PVal>, l: Loc) -> PVal {
    if m.dom().contains(l) { m[l] } else { ISet::empty() }
}

/// The provenance of the values of `srcs`, together.
pub open spec fn vunion(m: IMap<nat, PVal>, srcs: Seq<nat>) -> PVal {
    ISet::new(|p: Prov| exists|k: int| 0 <= k < srcs.len() && #[trigger] vget(m, srcs[k]).contains(p))
}

/// `v` names allocation `a`.
pub open spec fn names(v: PVal, a: nat) -> bool {
    exists|p: Prov| #[trigger] v.contains(p) && p.alloc == a
}

/// One statement; `None` where a load or a store goes through a pointer that does not name the
/// location's allocation (the run stops there). `ga(g)` is global `g`'s allocation.
pub open spec fn pstep(s: PState, st: PStmt, ga: spec_fn(nat) -> nat) -> Option<PState> {
    match st {
        PStmt::Op { dst, srcs, keep } => Some(
            PState { vars: s.vars.insert(dst, keep.intersect(vunion(s.vars, srcs))), ..s },
        ),
        PStmt::ToInt { dst, .. } => Some(PState { vars: s.vars.insert(dst, ISet::empty()), ..s }),
        PStmt::Load { dst, ptr, at } => if names(vget(s.vars, ptr), at.alloc) {
            Some(PState { vars: s.vars.insert(dst, lget(s.mem, at)), ..s })
        } else {
            None
        },
        PStmt::Store { ptr, at, src } => if names(vget(s.vars, ptr), at.alloc) {
            Some(PState { mem: s.mem.insert(at, vget(s.vars, src)), ..s })
        } else {
            None
        },
        PStmt::Global { dst, g } => Some(
            PState {
                vars: s.vars.insert(dst, ISet::empty().insert(Prov { alloc: ga(g), origin: Origin::Global(g) })),
                ..s
            },
        ),
        PStmt::Alloc { dst } => Some(
            PState {
                vars: s.vars.insert(dst, ISet::empty().insert(Prov { alloc: s.next, origin: Origin::Fresh(s.next) })),
                mem: s.mem,
                next: s.next + 1,
            },
        ),
    }
}

/// A run of the statements `ss`.
pub open spec fn prun(s: PState, ss: Seq<PStmt>, ga: spec_fn(nat) -> nat) -> Option<PState>
    decreases ss.len(),
{
    if ss.len() == 0 {
        Some(s)
    } else {
        match pstep(s, ss[0], ga) {
            Some(s1) => prun(s1, ss.drop_first(), ga),
            None => None,
        }
    }
}

/// The state where the call starts: argument `i` (variable `i`) with the provenance `args[i]`
/// (the allocations it names), memory with `mem0`, each labelled with its origin; `n0` is the id
/// of the body's first allocation.
pub open spec fn pinit(args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>, n0: nat) -> PState {
    PState {
        vars: IMap::new(
            |v: nat| v < args.len(),
            |v: nat| ISet::new(|p: Prov| p.origin == Origin::Arg(v) && args[v as int].contains(p.alloc)),
        ),
        mem: IMap::new(
            |l: Loc| mem0.dom().contains(l),
            |l: Loc| ISet::new(|p: Prov| p.origin == Origin::Stored(l) && mem0[l].contains(p.alloc)),
        ),
        next: n0,
    }
}

/// `x` is a global's allocation.
pub open spec fn pglobal(x: nat, ga: spec_fn(nat) -> nat) -> bool {
    exists|g: nat| #[trigger] ga(g) == x
}

/// The allocations that exist when the call starts come before the body's first: those its
/// arguments and memory name, and the globals'. `idata`: the locations that still hold the
/// program's initial data (a static's initial value, never written since the program started),
/// which names only globals.
pub open spec fn pctx_ok(args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>, ga: spec_fn(nat) -> nat,
    n0: nat, idata: ISet<Loc>) -> bool {
    &&& forall|i: int, a: nat| 0 <= i < args.len() && #[trigger] args[i].contains(a) ==> a < n0
    &&& forall|l: Loc, a: nat| mem0.dom().contains(l) && #[trigger] mem0[l].contains(a) ==> a < n0
    &&& forall|g: nat| #[trigger] ga(g) < n0
    &&& forall|l: Loc, a: nat|
        idata.contains(l) && mem0.dom().contains(l) && #[trigger] mem0[l].contains(a) ==> pglobal(
            a,
            ga,
        )
}

/// A provenance the run may hold: from an argument that names its allocation, from a value in
/// memory at the call that names it, from a global's name, or from one of the body's allocations.
pub open spec fn pallowed(p: Prov, args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>,
    ga: spec_fn(nat) -> nat, n0: nat, next: nat) -> bool {
    match p.origin {
        Origin::Arg(i) => i < args.len() && args[i as int].contains(p.alloc),
        Origin::Stored(l) => mem0.dom().contains(l) && mem0[l].contains(p.alloc),
        Origin::Global(g) => p.alloc == ga(g),
        Origin::Fresh(n) => p.alloc == n && n0 <= n < next,
    }
}

/// The run holds `p`: some variable's value or some location's carries it.
pub open spec fn pholds(s: PState, p: Prov) -> bool {
    ||| exists|v: nat| s.vars.dom().contains(v) && #[trigger] s.vars[v].contains(p)
    ||| exists|l: Loc| s.mem.dom().contains(l) && #[trigger] s.mem[l].contains(p)
}

/// Every provenance the state holds is allowed.
pub open spec fn pinv(s: PState, args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>,
    ga: spec_fn(nat) -> nat, n0: nat) -> bool {
    &&& n0 <= s.next
    &&& forall|v: nat, p: Prov| s.vars.dom().contains(v) && #[trigger] s.vars[v].contains(p)
        ==> pallowed(p, args, mem0, ga, n0, s.next)
    &&& forall|l: Loc, p: Prov| s.mem.dom().contains(l) && #[trigger] s.mem[l].contains(p)
        ==> pallowed(p, args, mem0, ga, n0, s.next)
}

pub proof fn lemma_pinit(args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>, ga: spec_fn(nat) -> nat,
    n0: nat)
    ensures
        pinv(pinit(args, mem0, n0), args, mem0, ga, n0),
{
}

/// A larger `next` allows more.
proof fn lemma_pallowed_grow(p: Prov, args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>,
    ga: spec_fn(nat) -> nat, n0: nat, next: nat, next2: nat)
    requires
        pallowed(p, args, mem0, ga, n0, next),
        next <= next2,
    ensures
        pallowed(p, args, mem0, ga, n0, next2),
{
}

/// Every statement keeps the invariant: no statement makes a provenance that is not allowed.
proof fn lemma_pstep(s: PState, st: PStmt, args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>,
    ga: spec_fn(nat) -> nat, n0: nat)
    requires
        pinv(s, args, mem0, ga, n0),
        pstep(s, st, ga) is Some,
    ensures
        pinv(pstep(s, st, ga)->Some_0, args, mem0, ga, n0),
{
    let s1 = pstep(s, st, ga)->Some_0;
    match st {
        PStmt::Op { dst, srcs, keep } => {
            assert forall|v: nat, p: Prov| s1.vars.dom().contains(v) && #[trigger] s1.vars[v].contains(
                p) implies pallowed(p, args, mem0, ga, n0, s1.next) by {
                if v == dst {
                    let k = choose|k: int| 0 <= k < srcs.len() && #[trigger] vget(s.vars, srcs[k]).contains(
                        p);
                    assert(s.vars.dom().contains(srcs[k]));
                }
            }
        },
        PStmt::ToInt { .. } => {},
        PStmt::Load { dst, ptr, at } => {
            assert forall|v: nat, p: Prov| s1.vars.dom().contains(v) && #[trigger] s1.vars[v].contains(
                p) implies pallowed(p, args, mem0, ga, n0, s1.next) by {
                if v == dst {
                    assert(s.mem.dom().contains(at));
                }
            }
        },
        PStmt::Store { ptr, at, src } => {
            assert forall|l: Loc, p: Prov| s1.mem.dom().contains(l) && #[trigger] s1.mem[l].contains(
                p) implies pallowed(p, args, mem0, ga, n0, s1.next) by {
                if l == at {
                    assert(s.vars.dom().contains(src));
                }
            }
        },
        PStmt::Global { dst, g } => {},
        PStmt::Alloc { dst } => {
            assert forall|v: nat, p: Prov| s1.vars.dom().contains(v) && #[trigger] s1.vars[v].contains(
                p) implies pallowed(p, args, mem0, ga, n0, s1.next) by {
                if v != dst {
                    lemma_pallowed_grow(p, args, mem0, ga, n0, s.next, s1.next);
                }
            }
            assert forall|l: Loc, p: Prov| s1.mem.dom().contains(l) && #[trigger] s1.mem[l].contains(
                p) implies pallowed(p, args, mem0, ga, n0, s1.next) by {
                lemma_pallowed_grow(p, args, mem0, ga, n0, s.next, s1.next);
            }
        },
    }
}

/// A run keeps the invariant.
pub proof fn lemma_prun(s: PState, ss: Seq<PStmt>, args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>,
    ga: spec_fn(nat) -> nat, n0: nat)
    requires
        pinv(s, args, mem0, ga, n0),
        prun(s, ss, ga) is Some,
    ensures
        pinv(prun(s, ss, ga)->Some_0, args, mem0, ga, n0),
    decreases ss.len(),
{
    if ss.len() > 0 {
        lemma_pstep(s, ss[0], args, mem0, ga, n0);
        lemma_prun(pstep(s, ss[0], ga)->Some_0, ss.drop_first(), args, mem0, ga, n0);
    }
}

/// A pointer into `x` derives from an argument that points into `x`, from a value in memory at
/// the call that points into `x`, or from the name of `x` as a global.
pub open spec fn pfrom_sources(p: Prov, x: nat, args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>,
    ga: spec_fn(nat) -> nat) -> bool {
    ||| p.origin matches Origin::Arg(i) && i < args.len() && args[i as int].contains(x)
    ||| p.origin matches Origin::Stored(l) && mem0.dom().contains(l) && mem0[l].contains(x)
    ||| p.origin matches Origin::Global(g) && ga(g) == x
}

/// **The closed list.** At the end of any run of the body (so at every point of every run: a
/// prefix of a run is a run), every pointer into an allocation `x` that exists when the call
/// starts derives from the call's arguments that point into `x`, from a pointer into `x` stored in
/// memory before the call, or from the name of `x` if it is a global.
pub proof fn theorem_closed_list(args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>,
    ga: spec_fn(nat) -> nat, n0: nat, idata: ISet<Loc>, x: nat, ss: Seq<PStmt>)
    requires
        pctx_ok(args, mem0, ga, n0, idata),
        x < n0,
        prun(pinit(args, mem0, n0), ss, ga) is Some,
    ensures
        forall|p: Prov| #[trigger] pholds(prun(pinit(args, mem0, n0), ss, ga)->Some_0, p) && p.alloc
            == x ==> pfrom_sources(p, x, args, mem0, ga),
{
    lemma_pinit(args, mem0, ga, n0);
    lemma_prun(pinit(args, mem0, n0), ss, args, mem0, ga, n0);
    let s = prun(pinit(args, mem0, n0), ss, ga)->Some_0;
    assert forall|p: Prov| #[trigger] pholds(s, p) && p.alloc == x implies pfrom_sources(
        p,
        x,
        args,
        mem0,
        ga,
    ) by {
        if exists|v: nat| s.vars.dom().contains(v) && #[trigger] s.vars[v].contains(p) {
            let v = choose|v: nat| s.vars.dom().contains(v) && #[trigger] s.vars[v].contains(p);
            assert(pallowed(p, args, mem0, ga, n0, s.next));
        } else {
            let l = choose|l: Loc| s.mem.dom().contains(l) && #[trigger] s.mem[l].contains(p);
            assert(pallowed(p, args, mem0, ga, n0, s.next));
        }
    }
}

/// `p` derives from an argument that points into `x`.
pub open spec fn pfrom_arg(p: Prov, x: nat, args: Seq<ISet<nat>>) -> bool {
    p.origin matches Origin::Arg(i) && i < args.len() && args[i as int].contains(x)
}

/// No argument points into `x`.
pub open spec fn pno_arg(x: nat, args: Seq<ISet<nat>>) -> bool {
    forall|i: int| 0 <= i < args.len() ==> !(#[trigger] args[i]).contains(x)
}

/// `p` derives from the program's own data and names: the name of `x` as a global, or a value of
/// the program's initial data in memory.
pub open spec fn pfrom_program(p: Prov, x: nat, ga: spec_fn(nat) -> nat, idata: ISet<Loc>) -> bool {
    ||| p.origin matches Origin::Global(g) && ga(g) == x
    ||| p.origin matches Origin::Stored(l) && idata.contains(l)
}

/// **The counted arguments.** Suppose that at the call every pointer into `x` in memory is in the
/// program's initial data (no pointer into `x` was stored since the program started: the escape
/// bit is clear), and that no argument points into `x` if `x` is a global (the static bit's
/// condition). Then every pointer into `x` that the body holds derives from the call's arguments
/// that point into `x`, the ones the placement check counts; or `x` is a global that no argument
/// points into, and they derive from its name or from the program's initial data, as in every
/// run of the proof.
pub proof fn theorem_closed_list_counted(args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>,
    ga: spec_fn(nat) -> nat, n0: nat, idata: ISet<Loc>, x: nat, ss: Seq<PStmt>)
    requires
        pctx_ok(args, mem0, ga, n0, idata),
        x < n0,
        prun(pinit(args, mem0, n0), ss, ga) is Some,
        forall|l: Loc| mem0.dom().contains(l) && #[trigger] mem0[l].contains(x) ==> idata.contains(l),
        pglobal(x, ga) ==> pno_arg(x, args),
    ensures
        forall|p: Prov| #[trigger] pholds(prun(pinit(args, mem0, n0), ss, ga)->Some_0, p) && p.alloc
            == x ==> {
            ||| !pglobal(x, ga) && pfrom_arg(p, x, args)
            ||| pglobal(x, ga) && pno_arg(x, args) && pfrom_program(p, x, ga, idata)
        },
{
    theorem_closed_list(args, mem0, ga, n0, idata, x, ss);
    let s = prun(pinit(args, mem0, n0), ss, ga)->Some_0;
    assert forall|p: Prov| #[trigger] pholds(s, p) && p.alloc == x implies {
        ||| !pglobal(x, ga) && pfrom_arg(p, x, args)
        ||| pglobal(x, ga) && pno_arg(x, args) && pfrom_program(p, x, ga, idata)
    } by {
        assert(pfrom_sources(p, x, args, mem0, ga));
        if !pglobal(x, ga) {
            if let Origin::Stored(l) = p.origin {
                assert(mem0[l].contains(x));
                assert(idata.contains(l));
                assert(pglobal(x, ga));
            }
            if let Origin::Global(g) = p.origin {
                assert(ga(g) == x);
            }
        } else {
            if let Origin::Arg(i) = p.origin {
                assert(args[i as int].contains(x));
            }
            if let Origin::Stored(l) = p.origin {
                assert(mem0[l].contains(x));
            }
        }
    }
}

// =============================================================================================
// The memory a body can reach
// =============================================================================================
//
// A harness with several calls leaves allocations of the earlier bodies that nothing names any
// more. No statement can reach them again (no pointer is made from an integer), so what they hold
// does not matter. `dead` names such allocations: a run that starts where no argument and no
// location outside them names one never reaches them.

/// `p` names no allocation of `dead`, and it was not loaded from one.
pub open spec fn plive_prov(p: Prov, dead: ISet<nat>) -> bool {
    &&& !dead.contains(p.alloc)
    &&& match p.origin {
        Origin::Stored(l) => !dead.contains(l.alloc),
        _ => true,
    }
}

/// The run does not reach the allocations `dead`: every provenance its variables hold, and every
/// one that a location outside them holds, is `plive_prov`.
pub open spec fn plive(s: PState, dead: ISet<nat>) -> bool {
    &&& forall|v: nat, p: Prov| s.vars.dom().contains(v) && #[trigger] s.vars[v].contains(p)
        ==> plive_prov(p, dead)
    &&& forall|l: Loc, p: Prov|
        s.mem.dom().contains(l) && !dead.contains(l.alloc) && #[trigger] s.mem[l].contains(p)
            ==> plive_prov(p, dead)
}

/// At the call, the allocations `dead` are out of reach: no argument names one, no location
/// outside them does, no global is one, and they exist.
pub open spec fn pdead_ok(args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>, ga: spec_fn(nat) -> nat,
    n0: nat, dead: ISet<nat>) -> bool {
    &&& forall|i: int, a: nat| 0 <= i < args.len() && #[trigger] args[i].contains(a) ==> !dead.contains(
        a,
    )
    &&& forall|l: Loc, a: nat|
        mem0.dom().contains(l) && !dead.contains(l.alloc) && #[trigger] mem0[l].contains(a)
            ==> !dead.contains(a)
    &&& forall|g: nat| !dead.contains(#[trigger] ga(g))
    &&& forall|a: nat| #[trigger] dead.contains(a) ==> a < n0
}

pub proof fn lemma_plive_init(args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>, ga: spec_fn(nat) -> nat,
    n0: nat, dead: ISet<nat>)
    requires
        pdead_ok(args, mem0, ga, n0, dead),
    ensures
        plive(pinit(args, mem0, n0), dead),
{
    let s = pinit(args, mem0, n0);
    assert forall|v: nat, p: Prov| s.vars.dom().contains(v) && #[trigger] s.vars[v].contains(p)
        implies plive_prov(p, dead) by {
        assert(args[v as int].contains(p.alloc));
    }
    assert forall|l: Loc, p: Prov|
        s.mem.dom().contains(l) && !dead.contains(l.alloc) && #[trigger] s.mem[l].contains(
            p,
        ) implies plive_prov(p, dead) by {
        assert(mem0[l].contains(p.alloc));
    }
}

/// Every statement keeps the run out of reach of `dead`: a load or a store goes through a pointer
/// that names its location's allocation, which is not one of them.
pub proof fn lemma_plive_step(s: PState, st: PStmt, ga: spec_fn(nat) -> nat, dead: ISet<nat>)
    requires
        plive(s, dead),
        forall|a: nat| #[trigger] dead.contains(a) ==> a < s.next,
        forall|g: nat| !dead.contains(#[trigger] ga(g)),
        pstep(s, st, ga) is Some,
    ensures
        plive(pstep(s, st, ga)->Some_0, dead),
        s.next <= pstep(s, st, ga)->Some_0.next,
{
    let s1 = pstep(s, st, ga)->Some_0;
    match st {
        PStmt::Op { dst, srcs, keep } => {
            assert forall|v: nat, p: Prov| s1.vars.dom().contains(v) && #[trigger] s1.vars[v].contains(
                p) implies plive_prov(p, dead) by {
                if v == dst {
                    let k = choose|k: int| 0 <= k < srcs.len() && #[trigger] vget(s.vars, srcs[k]).contains(
                        p);
                    assert(s.vars.dom().contains(srcs[k]));
                }
            }
        },
        PStmt::ToInt { .. } => {},
        PStmt::Load { dst, ptr, at } => {
            let p0 = choose|p0: Prov| #[trigger] vget(s.vars, ptr).contains(p0) && p0.alloc == at.alloc;
            assert(s.vars.dom().contains(ptr));
            assert(plive_prov(p0, dead));
            assert forall|v: nat, p: Prov| s1.vars.dom().contains(v) && #[trigger] s1.vars[v].contains(
                p) implies plive_prov(p, dead) by {
                if v == dst {
                    assert(s.mem.dom().contains(at));
                    assert(s.mem[at].contains(p));
                }
            }
        },
        PStmt::Store { ptr, at, src } => {
            let p0 = choose|p0: Prov| #[trigger] vget(s.vars, ptr).contains(p0) && p0.alloc == at.alloc;
            assert(s.vars.dom().contains(ptr));
            assert(plive_prov(p0, dead));
            assert forall|l: Loc, p: Prov|
                s1.mem.dom().contains(l) && !dead.contains(l.alloc) && #[trigger] s1.mem[l].contains(
                    p,
                ) implies plive_prov(p, dead) by {
                if l == at {
                    assert(s.vars.dom().contains(src));
                    assert(s.vars[src].contains(p));
                }
            }
        },
        PStmt::Global { dst, g } => {},
        PStmt::Alloc { dst } => {
            assert(!dead.contains(s.next));
        },
    }
}

pub proof fn lemma_plive_run(s: PState, ss: Seq<PStmt>, ga: spec_fn(nat) -> nat, dead: ISet<nat>)
    requires
        plive(s, dead),
        forall|a: nat| #[trigger] dead.contains(a) ==> a < s.next,
        forall|g: nat| !dead.contains(#[trigger] ga(g)),
        prun(s, ss, ga) is Some,
    ensures
        plive(prun(s, ss, ga)->Some_0, dead),
    decreases ss.len(),
{
    if ss.len() > 0 {
        lemma_plive_step(s, ss[0], ga, dead);
        lemma_plive_run(pstep(s, ss[0], ga)->Some_0, ss.drop_first(), ga, dead);
    }
}

/// The run holds `p` in a variable, or in a location outside the allocations `dead`.
pub open spec fn plive_holds(s: PState, p: Prov, dead: ISet<nat>) -> bool {
    ||| exists|v: nat| s.vars.dom().contains(v) && #[trigger] s.vars[v].contains(p)
    ||| exists|l: Loc|
        s.mem.dom().contains(l) && !dead.contains(l.alloc) && #[trigger] s.mem[l].contains(p)
}

proof fn lemma_live_case(p: Prov, args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>,
    ga: spec_fn(nat) -> nat, n0: nat, next: nat, idata: ISet<Loc>, x: nat, dead: ISet<nat>)
    requires
        pctx_ok(args, mem0, ga, n0, idata),
        pallowed(p, args, mem0, ga, n0, next),
        plive_prov(p, dead),
        p.alloc == x,
        x < n0,
        forall|l: Loc|
            mem0.dom().contains(l) && !dead.contains(l.alloc) && #[trigger] mem0[l].contains(x)
                ==> idata.contains(l),
        pglobal(x, ga) ==> pno_arg(x, args),
    ensures
        ({
            ||| !pglobal(x, ga) && pfrom_arg(p, x, args)
            ||| pglobal(x, ga) && pno_arg(x, args) && pfrom_program(p, x, ga, idata)
        }),
{
    match p.origin {
        Origin::Arg(i) => {
            if pglobal(x, ga) {
                assert(!args[i as int].contains(x));
            }
        },
        Origin::Stored(l) => {
            assert(mem0[l].contains(x));
            assert(idata.contains(l));
            assert(pglobal(x, ga));
        },
        Origin::Global(g) => {
            assert(ga(g) == x);
            assert(pglobal(x, ga));
        },
        Origin::Fresh(n) => {},
    }
}

/// **The counted arguments, in the memory the body can reach.** As
/// `theorem_closed_list_counted`, with the premise on memory only outside allocations that nothing
/// at the call names (`dead`), and the conclusion for what the body's variables and the memory it
/// can reach hold.
pub proof fn theorem_closed_list_live(args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>,
    ga: spec_fn(nat) -> nat, n0: nat, idata: ISet<Loc>, x: nat, ss: Seq<PStmt>, dead: ISet<nat>)
    requires
        pctx_ok(args, mem0, ga, n0, idata),
        pdead_ok(args, mem0, ga, n0, dead),
        x < n0,
        prun(pinit(args, mem0, n0), ss, ga) is Some,
        forall|l: Loc|
            mem0.dom().contains(l) && !dead.contains(l.alloc) && #[trigger] mem0[l].contains(x)
                ==> idata.contains(l),
        pglobal(x, ga) ==> pno_arg(x, args),
    ensures
        forall|p: Prov| #[trigger]
            plive_holds(prun(pinit(args, mem0, n0), ss, ga)->Some_0, p, dead) && p.alloc == x
                ==> {
                ||| !pglobal(x, ga) && pfrom_arg(p, x, args)
                ||| pglobal(x, ga) && pno_arg(x, args) && pfrom_program(p, x, ga, idata)
            },
{
    lemma_pinit(args, mem0, ga, n0);
    lemma_prun(pinit(args, mem0, n0), ss, args, mem0, ga, n0);
    lemma_plive_init(args, mem0, ga, n0, dead);
    lemma_plive_run(pinit(args, mem0, n0), ss, ga, dead);
    let s = prun(pinit(args, mem0, n0), ss, ga)->Some_0;
    assert forall|p: Prov| #[trigger] plive_holds(s, p, dead) && p.alloc == x implies {
        ||| !pglobal(x, ga) && pfrom_arg(p, x, args)
        ||| pglobal(x, ga) && pno_arg(x, args) && pfrom_program(p, x, ga, idata)
    } by {
        if exists|v: nat| s.vars.dom().contains(v) && #[trigger] s.vars[v].contains(p) {
            let v = choose|v: nat| s.vars.dom().contains(v) && #[trigger] s.vars[v].contains(p);
            assert(pallowed(p, args, mem0, ga, n0, s.next));
            assert(plive_prov(p, dead));
            lemma_live_case(p, args, mem0, ga, n0, s.next, idata, x, dead);
        } else {
            let l = choose|l: Loc|
                s.mem.dom().contains(l) && !dead.contains(l.alloc) && #[trigger] s.mem[l].contains(p);
            assert(pallowed(p, args, mem0, ga, n0, s.next));
            assert(plive_prov(p, dead));
            lemma_live_case(p, args, mem0, ga, n0, s.next, idata, x, dead);
        }
    }
}

// =============================================================================================
// Several calls: the escape bit after a stub
// =============================================================================================
//
// The premise of `theorem_closed_list_live` that no pointer into `x` was stored in memory is a
// statement about the real program, every call of which runs its body; Kani's run computes the
// escape bit with stubs instead. The bodies' own stores never reach an escape site there: a stub
// havocs its `modifies` targets with values, and the bytes a body would have stored keep the
// provenance of the pointers they came from. Kani's rule: the bytes of the `modifies` targets of
// every stub whose call may hold a pointer into `x` (a counted pointer of the call points into
// `x`, or `x` is a global) count, summed from the harness's start, and once they can hold a
// pointer, the bit stays set at every later stub's return. The rule needs a hypothesis on such a
// body while the count is smaller: of the memory that exists at its call, it writes only its
// `modifies` targets, and fewer bytes than a pointer's carry no provenance, so it adds none
// there; and its result carries none (its stub gives it a typed value havoc). With that rule, a
// clear bit at a call means that, in the real program, no pointer into `x` is in the memory the
// call can reach, outside the program's initial data: the bodies of the calls that cannot hold one
// store none (`theorem_closed_list_live`), and the others leave theirs only in their own
// allocations, which nothing names after them.

/// The size of a pointer, in bytes, on Kani's targets.
pub open spec fn psize() -> nat {
    8
}

/// The harness's state in the real program: its variables and memory, by the allocations each
/// value names; the next allocation's id; the locations that still hold the program's initial data
/// (written by no statement yet, or holding pointers into globals only); the escape bit and the
/// count of havocked bytes as Kani's run computes them along the same code of the harness; and the
/// allocations of earlier bodies that nothing names any more (`dead`, for the proof only).
pub struct HState {
    pub vars: IMap<nat, ISet<nat>>,
    pub mem: IMap<Loc, ISet<nat>>,
    pub next: nat,
    pub idata: ISet<Loc>,
    pub esc: bool,
    pub hb: nat,
    pub dead: ISet<nat>,
}

/// An item of the harness's run.
pub enum HItem {
    /// A statement of the harness's own code.
    Code(PStmt),
    /// A call of a function with a footprint, which Kani's run replaces by its stub. The body runs
    /// with the values of `args` as its first variables and the harness's memory; its variable `res`
    /// is the call's result, which goes to `dst`; `tb` is the size of its stub's `modifies` targets,
    /// in bytes.
    Call { args: Seq<nat>, body: Seq<PStmt>, res: nat, dst: nat, tb: nat },
}

pub open spec fn hget(m: IMap<nat, ISet<nat>>, v: nat) -> ISet<nat> {
    if m.dom().contains(v) { m[v] } else { ISet::empty() }
}

pub open spec fn hlget(m: IMap<Loc, ISet<nat>>, l: Loc) -> ISet<nat> {
    if m.dom().contains(l) { m[l] } else { ISet::empty() }
}

/// The allocations a value names, without the origins.
pub open spec fn plain(v: PVal) -> ISet<nat> {
    ISet::new(|a: nat| names(v, a))
}

pub open spec fn plain_mem(m: IMap<Loc, PVal>) -> IMap<Loc, ISet<nat>> {
    IMap::new(|l: Loc| m.dom().contains(l), |l: Loc| plain(m[l]))
}

pub open spec fn hunion(m: IMap<nat, ISet<nat>>, srcs: Seq<nat>) -> ISet<nat> {
    ISet::new(|a: nat| exists|k: int| 0 <= k < srcs.len() && #[trigger] hget(m, srcs[k]).contains(a))
}

pub open spec fn keep_allocs(keep: ISet<Prov>) -> ISet<nat> {
    ISet::new(|a: nat| exists|p: Prov| #[trigger] keep.contains(p) && p.alloc == a)
}

/// A statement of the harness's code. Kani's escape sites set the bit at every store of a value
/// that names `x` (the escape bit's hypothesis on the code); a store ends a location's initial data.
pub open spec fn hcode(h: HState, st: PStmt, ga: spec_fn(nat) -> nat, x: nat) -> Option<HState> {
    match st {
        PStmt::Op { dst, srcs, keep } => Some(
            HState { vars: h.vars.insert(dst, keep_allocs(keep).intersect(hunion(h.vars, srcs))), ..h },
        ),
        PStmt::ToInt { dst, .. } => Some(HState { vars: h.vars.insert(dst, ISet::empty()), ..h }),
        PStmt::Load { dst, ptr, at } => if hget(h.vars, ptr).contains(at.alloc) {
            Some(HState { vars: h.vars.insert(dst, hlget(h.mem, at)), ..h })
        } else {
            None
        },
        PStmt::Store { ptr, at, src } => if hget(h.vars, ptr).contains(at.alloc) {
            Some(
                HState {
                    mem: h.mem.insert(at, hget(h.vars, src)),
                    idata: h.idata.remove(at),
                    esc: h.esc || hget(h.vars, src).contains(x),
                    ..h
                },
            )
        } else {
            None
        },
        PStmt::Global { dst, g } => Some(
            HState { vars: h.vars.insert(dst, ISet::empty().insert(ga(g))), ..h },
        ),
        PStmt::Alloc { dst } => Some(
            HState { vars: h.vars.insert(dst, ISet::empty().insert(h.next)), next: h.next + 1, ..h },
        ),
    }
}

/// The arguments of a call, by the allocations each names.
pub open spec fn hargs(h: HState, args: Seq<nat>) -> Seq<ISet<nat>> {
    Seq::new(args.len(), |i: int| hget(h.vars, args[i]))
}

/// The body of the call may hold a pointer into `x`: a counted pointer of the call points into
/// `x`, or `x` is a global (where Kani counts the bytes of the stub's havoc).
pub open spec fn hxcap(h: HState, args: Seq<nat>, ga: spec_fn(nat) -> nat, x: nat) -> bool {
    (exists|i: int| 0 <= i < args.len() && #[trigger] hget(h.vars, args[i]).contains(x)) || pglobal(
        x,
        ga,
    )
}

/// A call: its body runs from the harness's state. `None` where a load or a store of the body
/// stops it, or where the body allocates `x`: the tracked allocation is one of Kani's run, which
/// runs the stub and has none of the body's allocations. Where the body may hold a pointer into
/// `x`, the stub's havocked bytes count, the bit stays set once the count can hold a pointer, and
/// the body's allocations join `dead` (nothing names them after the call, by the hypothesis on
/// such a body, `hhavoc_ok`, wherever the bit stays clear).
pub open spec fn hcall(h: HState, args: Seq<nat>, body: Seq<PStmt>, res: nat, dst: nat, tb: nat,
    ga: spec_fn(nat) -> nat, x: nat) -> Option<HState> {
    match prun(pinit(hargs(h, args), h.mem, h.next), body, ga) {
        Some(pf) => if h.next <= x < pf.next {
            None
        } else {
            let mem = plain_mem(pf.mem);
            let cap = hxcap(h, args, ga, x);
            let hb = if cap { h.hb + tb } else { h.hb };
            Some(
                HState {
                    vars: h.vars.insert(dst, plain(vget(pf.vars, res))),
                    mem,
                    next: pf.next,
                    idata: ISet::new(
                        |l: Loc|
                            h.idata.contains(l) && forall|a: nat| #[trigger] hlget(mem, l).contains(a)
                                ==> pglobal(a, ga),
                    ),
                    esc: h.esc || hb >= psize(),
                    hb,
                    dead: if cap {
                        ISet::new(|a: nat| h.dead.contains(a) || (h.next <= a && a < pf.next))
                    } else {
                        h.dead
                    },
                },
            )
        },
        None => None,
    }
}

/// The hypothesis on a body that may hold a pointer into `x` while the havocked bytes, its own
/// with the earlier ones, cannot hold a pointer: outside its own allocations it adds no
/// provenance to memory (of the memory that exists at the call it writes only its `modifies`
/// targets, and fewer bytes than a pointer's carry no provenance), and its result carries none
/// (its stub's result is a typed value havoc).
pub open spec fn hhavoc_ok(h: HState, args: Seq<nat>, body: Seq<PStmt>, res: nat, tb: nat,
    ga: spec_fn(nat) -> nat, x: nat) -> bool {
    (hxcap(h, args, ga, x) && h.hb + tb < psize()) ==> match prun(
        pinit(hargs(h, args), h.mem, h.next),
        body,
        ga,
    ) {
        Some(pf) => {
            &&& forall|a: nat| !(#[trigger] names(vget(pf.vars, res), a))
            &&& forall|l: Loc, a: nat|
                !(h.next <= l.alloc && l.alloc < pf.next) && #[trigger] names(lget(pf.mem, l), a)
                    ==> hlget(h.mem, l).contains(a)
        },
        None => true,
    }
}

pub open spec fn hitem(h: HState, it: HItem, ga: spec_fn(nat) -> nat, x: nat) -> Option<HState> {
    match it {
        HItem::Code(st) => hcode(h, st, ga, x),
        HItem::Call { args, body, res, dst, tb } => hcall(h, args, body, res, dst, tb, ga, x),
    }
}

/// The hypothesis at an item: `hhavoc_ok` at a call.
pub open spec fn hhyp(h: HState, it: HItem, ga: spec_fn(nat) -> nat, x: nat) -> bool {
    match it {
        HItem::Code(_) => true,
        HItem::Call { args, body, res, dst, tb } => hhavoc_ok(h, args, body, res, tb, ga, x),
    }
}

/// A run of the harness's items.
pub open spec fn hrun(h: HState, items: Seq<HItem>, ga: spec_fn(nat) -> nat, x: nat) -> Option<
    HState,
>
    decreases items.len(),
{
    if items.len() == 0 {
        Some(h)
    } else {
        match hitem(h, items[0], ga, x) {
            Some(h1) => hrun(h1, items.drop_first(), ga, x),
            None => None,
        }
    }
}

/// The hypothesis at every item of the run.
pub open spec fn hrun_hyp(h: HState, items: Seq<HItem>, ga: spec_fn(nat) -> nat, x: nat) -> bool
    decreases items.len(),
{
    if items.len() == 0 {
        true
    } else {
        hhyp(h, items[0], ga, x) && match hitem(h, items[0], ga, x) {
            Some(h1) => hrun_hyp(h1, items.drop_first(), ga, x),
            None => true,
        }
    }
}

/// The allocations the state names exist (come before `next`), and so do the globals; the initial
/// data names only globals.
pub open spec fn hwf(h: HState, ga: spec_fn(nat) -> nat) -> bool {
    &&& forall|v: nat, a: nat| h.vars.dom().contains(v) && #[trigger] h.vars[v].contains(a) ==> a
        < h.next
    &&& forall|l: Loc, a: nat| h.mem.dom().contains(l) && #[trigger] h.mem[l].contains(a) ==> a
        < h.next
    &&& forall|g: nat| #[trigger] ga(g) < h.next
    &&& forall|l: Loc, a: nat|
        h.idata.contains(l) && h.mem.dom().contains(l) && #[trigger] h.mem[l].contains(a) ==> pglobal(
            a,
            ga,
        )
}

/// Nothing names the allocations `dead`: no variable, no location outside them; no global is one,
/// and they exist.
pub open spec fn hdead_ok(h: HState, ga: spec_fn(nat) -> nat) -> bool {
    &&& forall|v: nat, a: nat| h.vars.dom().contains(v) && #[trigger] h.vars[v].contains(a)
        ==> !h.dead.contains(a)
    &&& forall|l: Loc, a: nat|
        h.mem.dom().contains(l) && !h.dead.contains(l.alloc) && #[trigger] h.mem[l].contains(a)
            ==> !h.dead.contains(a)
    &&& forall|g: nat| !h.dead.contains(#[trigger] ga(g))
    &&& forall|a: nat| #[trigger] h.dead.contains(a) ==> a < h.next
}

/// What a clear escape bit says: every location outside `dead` that holds a pointer into `x`
/// holds the program's initial data.
pub open spec fn hv1(h: HState, x: nat) -> bool {
    forall|l: Loc|
        h.mem.dom().contains(l) && !h.dead.contains(l.alloc) && #[trigger] h.mem[l].contains(x)
            ==> h.idata.contains(l)
}

pub open spec fn hinv(h: HState, ga: spec_fn(nat) -> nat, x: nat) -> bool {
    &&& hwf(h, ga)
    &&& h.hb >= psize() ==> h.esc
    &&& h.esc || (hdead_ok(h, ga) && hv1(h, x))
}

pub proof fn lemma_hcode(h: HState, st: PStmt, ga: spec_fn(nat) -> nat, x: nat)
    requires
        hinv(h, ga, x),
        hcode(h, st, ga, x) is Some,
    ensures
        hinv(hcode(h, st, ga, x)->Some_0, ga, x),
{
    let h1 = hcode(h, st, ga, x)->Some_0;
    match st {
        PStmt::Op { dst, srcs, keep } => {
            assert forall|v: nat, a: nat| h1.vars.dom().contains(v) && #[trigger] h1.vars[v].contains(
                a) implies a < h1.next && (!h.esc ==> !h1.dead.contains(a)) by {
                if v == dst {
                    let k = choose|k: int| 0 <= k < srcs.len() && #[trigger] hget(h.vars, srcs[k]).contains(
                        a);
                    assert(h.vars.dom().contains(srcs[k]));
                }
            }
        },
        PStmt::Load { dst, ptr, at } => {
            assert(h.vars.dom().contains(ptr));
            assert forall|v: nat, a: nat| h1.vars.dom().contains(v) && #[trigger] h1.vars[v].contains(
                a) implies a < h1.next && (!h.esc ==> !h1.dead.contains(a)) by {
                if v == dst {
                    assert(h.mem.dom().contains(at));
                    assert(h.mem[at].contains(a));
                }
            }
        },
        PStmt::Store { ptr, at, src } => {
            assert(h.vars.dom().contains(ptr));
            assert forall|l: Loc, a: nat| h1.mem.dom().contains(l) && #[trigger] h1.mem[l].contains(a)
                implies a < h1.next && (!h.esc && !h1.dead.contains(l.alloc) ==> !h1.dead.contains(
                a)) by {
                if l == at {
                    assert(h.vars.dom().contains(src));
                    assert(h.vars[src].contains(a));
                }
            }
            if !h1.esc {
                assert forall|l: Loc|
                    h1.mem.dom().contains(l) && !h1.dead.contains(l.alloc) && #[trigger] h1.mem[l].contains(
                        x,
                    ) implies h1.idata.contains(l) by {
                    if l == at {
                        assert(!hget(h.vars, src).contains(x));
                    }
                }
            }
        },
        PStmt::Alloc { dst } => {
            if !h.esc {
                assert(!h.dead.contains(h.next));
            }
        },
        _ => {},
    }
}

/// Every allocation a state of the body names exists.
pub proof fn lemma_pallowed_exists(p: Prov, args: Seq<ISet<nat>>, mem0: IMap<Loc, ISet<nat>>,
    ga: spec_fn(nat) -> nat, n0: nat, next: nat)
    requires
        pctx_ok(args, mem0, ga, n0, ISet::empty()),
        pallowed(p, args, mem0, ga, n0, next),
        n0 <= next,
    ensures
        p.alloc < next,
{
}

pub proof fn lemma_hcall(h: HState, args: Seq<nat>, body: Seq<PStmt>, res: nat, dst: nat, tb: nat,
    ga: spec_fn(nat) -> nat, x: nat)
    requires
        hinv(h, ga, x),
        hhavoc_ok(h, args, body, res, tb, ga, x),
        hcall(h, args, body, res, dst, tb, ga, x) is Some,
    ensures
        hinv(hcall(h, args, body, res, dst, tb, ga, x)->Some_0, ga, x),
{
    let a = hargs(h, args);
    let p0 = pinit(a, h.mem, h.next);
    assert(pctx_ok(a, h.mem, ga, h.next, ISet::empty())) by {
        assert forall|i: int, b: nat| 0 <= i < a.len() && #[trigger] a[i].contains(b) implies b
            < h.next by {
            assert(h.vars.dom().contains(args[i]));
        }
    }
    lemma_pinit(a, h.mem, ga, h.next);
    lemma_prun(p0, body, a, h.mem, ga, h.next);
    let pf = prun(p0, body, ga)->Some_0;
    let h1 = hcall(h, args, body, res, dst, tb, ga, x)->Some_0;
    assert forall|v: nat, b: nat| h1.vars.dom().contains(v) && #[trigger] h1.vars[v].contains(b)
        implies b < h1.next by {
        if v == dst {
            let p = choose|p: Prov| #[trigger] vget(pf.vars, res).contains(p) && p.alloc == b;
            assert(pf.vars.dom().contains(res));
            lemma_pallowed_exists(p, a, h.mem, ga, h.next, pf.next);
        }
    }
    assert forall|l: Loc, b: nat| h1.mem.dom().contains(l) && #[trigger] h1.mem[l].contains(b)
        implies b < h1.next by {
        let p = choose|p: Prov| #[trigger] pf.mem[l].contains(p) && p.alloc == b;
        lemma_pallowed_exists(p, a, h.mem, ga, h.next, pf.next);
    }
    assert(h.next <= pf.next);
    assert forall|l: Loc, b: nat|
        h1.idata.contains(l) && h1.mem.dom().contains(l) && #[trigger] h1.mem[l].contains(b) implies pglobal(
        b,
        ga,
    ) by {
        assert(hlget(h1.mem, l) == h1.mem[l]);
    }
    if !h1.esc {
        assert(!h.esc);
        assert(pdead_ok(a, h.mem, ga, h.next, h.dead)) by {
            assert forall|i: int, b: nat| 0 <= i < a.len() && #[trigger] a[i].contains(b) implies !h.dead.contains(
                b) by {
                assert(h.vars.dom().contains(args[i]));
            }
        }
        lemma_plive_init(a, h.mem, ga, h.next, h.dead);
        lemma_plive_run(p0, body, ga, h.dead);
        if hxcap(h, args, ga, x) {
            // The body may hold a pointer into `x`, and the havocked bytes cannot hold a pointer:
            // the hypothesis. What memory outside the body's allocations holds after the call, it
            // held before; the result names nothing; the body's allocations are out of reach.
            assert(h.hb + tb < psize());
            assert forall|v: nat, b: nat| h1.vars.dom().contains(v) && #[trigger] h1.vars[v].contains(
                b) implies !h1.dead.contains(b) by {
                if v == dst {
                    assert(names(vget(pf.vars, res), b));
                } else {
                    assert(h.vars[v].contains(b));
                }
            }
            assert forall|l: Loc, b: nat|
                h1.mem.dom().contains(l) && !h1.dead.contains(l.alloc) && #[trigger] h1.mem[l].contains(
                    b,
                ) implies !h1.dead.contains(b) by {
                assert(lget(pf.mem, l) == pf.mem[l]);
                assert(names(lget(pf.mem, l), b));
                assert(hlget(h.mem, l).contains(b));
                assert(h.mem.dom().contains(l));
                assert(h.mem[l].contains(b));
            }
            assert forall|l: Loc|
                h1.mem.dom().contains(l) && !h1.dead.contains(l.alloc) && #[trigger] h1.mem[l].contains(
                    x,
                ) implies h1.idata.contains(l) by {
                assert(lget(pf.mem, l) == pf.mem[l]);
                assert(names(lget(pf.mem, l), x));
                assert(hlget(h.mem, l).contains(x));
                assert(h.mem.dom().contains(l));
                assert(h.mem[l].contains(x));
                assert(h.idata.contains(l));
                assert forall|b: nat| #[trigger] hlget(h1.mem, l).contains(b) implies pglobal(b, ga) by {
                    assert(hlget(h1.mem, l) == h1.mem[l]);
                    assert(names(lget(pf.mem, l), b));
                    assert(hlget(h.mem, l).contains(b));
                    assert(h.mem[l].contains(b));
                }
            }
        } else {
            // Nothing in the body's run that it can reach names `x`: no argument does, no location
            // of memory it can reach did (it would hold initial data, which names only globals), `x`
            // is no global, and the body did not allocate it.
            assert forall|v: nat, b: nat| h1.vars.dom().contains(v) && #[trigger] h1.vars[v].contains(
                b) implies !h1.dead.contains(b) by {
                if v == dst {
                    let p = choose|p: Prov| #[trigger] vget(pf.vars, res).contains(p) && p.alloc == b;
                    assert(pf.vars.dom().contains(res));
                    assert(plive_prov(p, h.dead));
                }
            }
            assert forall|l: Loc, b: nat|
                h1.mem.dom().contains(l) && !h1.dead.contains(l.alloc) && #[trigger] h1.mem[l].contains(
                    b,
                ) implies !h1.dead.contains(b) by {
                let p = choose|p: Prov| #[trigger] pf.mem[l].contains(p) && p.alloc == b;
                assert(plive_prov(p, h.dead));
            }
            assert forall|l: Loc|
                h1.mem.dom().contains(l) && !h1.dead.contains(l.alloc) && #[trigger] h1.mem[l].contains(
                    x,
                ) implies h1.idata.contains(l) by {
                let p = choose|p: Prov| #[trigger] pf.mem[l].contains(p) && p.alloc == x;
                assert(pallowed(p, a, h.mem, ga, h.next, pf.next));
                assert(plive_prov(p, h.dead));
                match p.origin {
                    Origin::Arg(i) => {
                        assert(hget(h.vars, args[i as int]).contains(x));
                    },
                    Origin::Stored(l0) => {
                        assert(h.mem[l0].contains(x));
                        assert(h.idata.contains(l0));
                    },
                    Origin::Global(g) => {
                        assert(ga(g) == x);
                    },
                    Origin::Fresh(n) => {},
                }
            }
        }
    }
}

proof fn lemma_hrun(h: HState, items: Seq<HItem>, ga: spec_fn(nat) -> nat, x: nat)
    requires
        hinv(h, ga, x),
        hrun_hyp(h, items, ga, x),
        hrun(h, items, ga, x) is Some,
    ensures
        hinv(hrun(h, items, ga, x)->Some_0, ga, x),
    decreases items.len(),
{
    if items.len() > 0 {
        match items[0] {
            HItem::Code(st) => lemma_hcode(h, st, ga, x),
            HItem::Call { args, body, res, dst, tb } => lemma_hcall(h, args, body, res, dst, tb, ga, x),
        }
        lemma_hrun(hitem(h, items[0], ga, x)->Some_0, items.drop_first(), ga, x);
    }
}

/// The harness's start: no variable, memory holding the program's initial data (the statics),
/// which names only globals; the escape bit clear, no byte havocked, nothing out of reach.
pub open spec fn hstart_ok(h: HState, ga: spec_fn(nat) -> nat) -> bool {
    &&& hwf(h, ga)
    &&& !h.esc
    &&& h.hb == 0
    &&& h.dead == ISet::<nat>::empty()
    &&& forall|l: Loc| #[trigger] h.mem.dom().contains(l) ==> h.idata.contains(l)
}

/// **The escape bit after stubs.** In a run of the harness from its start, with the hypothesis on
/// the bodies (`hrun_hyp`), at every call where Kani's escape bit is clear (`!h.esc`, the state
/// before the call), the real program meets the premises of `theorem_closed_list_live` other than
/// the static bit's: the allocations exist (`pctx_ok`), nothing at the call names the allocations
/// that bodies left out of reach (`pdead_ok`), and every location outside them that holds a
/// pointer into `x` holds the program's initial data. The rule this needs from Kani is `hcall`'s:
/// the havocked bytes of the stubs whose calls may hold a pointer into `x`, summed, keep the bit
/// set once they can hold a pointer.
pub proof fn theorem_stubs_escape(h0: HState, items: Seq<HItem>, h: HState, args: Seq<nat>,
    ga: spec_fn(nat) -> nat, x: nat)
    requires
        hstart_ok(h0, ga),
        hrun_hyp(h0, items, ga, x),
        hrun(h0, items, ga, x) == Some(h),
        !h.esc,
    ensures
        pctx_ok(hargs(h, args), h.mem, ga, h.next, h.idata),
        pdead_ok(hargs(h, args), h.mem, ga, h.next, h.dead),
        forall|l: Loc|
            h.mem.dom().contains(l) && !h.dead.contains(l.alloc) && #[trigger] h.mem[l].contains(x)
                ==> h.idata.contains(l),
{
    assert(hinv(h0, ga, x));
    lemma_hrun(h0, items, ga, x);
    let a = hargs(h, args);
    assert forall|i: int, b: nat| 0 <= i < a.len() && #[trigger] a[i].contains(b) implies b
        < h.next && !h.dead.contains(b) by {
        assert(h.vars.dom().contains(args[i]));
    }
}

/// **The closed list at every call.** In a run of the harness from its start, with the hypothesis
/// on the bodies, at a call where Kani's escape bit is clear and the static bit's check passes (no
/// argument points into `x` if it is a global), every pointer into `x` that the body holds, in its
/// variables and in the memory it can reach, derives from the call's arguments that point into
/// `x`, the ones the placement check counts; or `x` is a global that no argument points into, and
/// they derive from its name and the program's initial data.
pub proof fn theorem_stubs_closed(h0: HState, items: Seq<HItem>, h: HState, args: Seq<nat>,
    body: Seq<PStmt>, ga: spec_fn(nat) -> nat, x: nat)
    requires
        hstart_ok(h0, ga),
        hrun_hyp(h0, items, ga, x),
        hrun(h0, items, ga, x) == Some(h),
        !h.esc,
        x < h.next,
        pglobal(x, ga) ==> pno_arg(x, hargs(h, args)),
        prun(pinit(hargs(h, args), h.mem, h.next), body, ga) is Some,
    ensures
        forall|p: Prov| #[trigger]
            plive_holds(prun(pinit(hargs(h, args), h.mem, h.next), body, ga)->Some_0, p, h.dead)
                && p.alloc == x ==> {
                ||| !pglobal(x, ga) && pfrom_arg(p, x, hargs(h, args))
                ||| pglobal(x, ga) && pno_arg(x, hargs(h, args)) && pfrom_program(p, x, ga, h.idata)
            },
{
    theorem_stubs_escape(h0, items, h, args, ga, x);
    theorem_closed_list_live(hargs(h, args), h.mem, ga, h.next, h.idata, x, body, h.dead);
}

} // verus!
