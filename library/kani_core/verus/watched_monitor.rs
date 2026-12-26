// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The watched-tag monitor, and the proof that it rejects a run exactly when the tree monitor's
//! semantics (`AbsState`, in `aliasing_monitor.rs`) does.
//!
//! Kani's tree monitor tracks one byte and, at that byte, every tag. The watched-tag monitor
//! tracks one byte, one tag `w` and one protected tag `t`. Each pointer carries two bits instead
//! of a tag number: "`w` is above me" and "`t` is above me". `w` and `t` are chosen lazily, at
//! the retag that creates them, behind a latch, so every pointer created earlier has the bits 0.
//!
//! Part 1 restates the tree semantics as a function of a run: the transitions of
//! `aliasing_monitor.rs` (`local_step`, `foreign_step`, `retag_node`, `local_set`,
//! `foreign_set`, `wild_access`, `strong_ub`, `end_skipped`), applied to every tag. Part 2 is the
//! watched monitor. Part 3 is the driver that feeds the same run to the watched monitor, with
//! the bits each pointer carries. Parts 4 to 7 prove the reduction theorem. Part 8 shows that
//! the results `kani_aliasing_monitor!` decides are those of the tree semantics.
//!
//! The modules `watched_impl` and `watched_compose` prove that the Rust watched-tag monitor
//! implements Part 2.
//!
//! Run: `verus library/kani_core/verus/watched_monitor.rs` (see README.md).

#![allow(unused_imports)]

use vstd::prelude::*;

#[path = "aliasing_monitor.rs"]
pub mod tree;

/// The proof that the Rust watched-tag monitor (`kani_aliasing_watched_monitor!` in
/// `../src/aliasing_watched_monitor.rs`) implements this monitor (see README.md).
#[path = "watched_impl.rs"]
pub mod watched_impl;

#[path = "watched_compose.rs"]
pub mod watched_compose;

/// Facts of the tree semantics that the handling of pointers created from integers relies on.
#[path = "watched_wild.rs"]
pub mod watched_wild;

/// The watched-tag monitor with `k` exposure slots, as spec functions on one state, and what is
/// proved of them.
#[path = "watched_kspec.rs"]
pub mod watched_kspec;

#[path = "watched_kcompose.rs"]
pub mod watched_kcompose;

/// Loops with a contract: what the instrumentation relies on from the head, latch and
/// `usable` functions.
#[path = "watched_kloop.rs"]
pub mod watched_kloop;

/// The `k + 1` rule: the exposed tags are the exposed slots and the root, or `many_exposed`.
#[path = "watched_kexpose.rs"]
pub mod watched_kexpose;

#[path = "watched_kwild.rs"]
pub mod watched_kwild;

#[path = "watched_kperm.rs"]
pub mod watched_kperm;

#[path = "watched_kalarm.rs"]
pub mod watched_kalarm;

#[path = "watched_kcomplete.rs"]
pub mod watched_kcomplete;

#[path = "watched_kinst.rs"]
pub mod watched_kinst;

/// `noexp`'s remainder (theorem 20): `T` empty or at a mutable reference, no exposure slot.
#[path = "watched_knoexp.rs"]
pub mod watched_knoexp;

/// Theorem 21 along runs: the loop head covers the states where iterations end.
#[path = "watched_kloopr.rs"]
pub mod watched_kloopr;

/// Loop contracts: the contract run against the unrolled run (`k = 0`).
#[path = "watched_kcontract.rs"]
pub mod watched_kcontract;

/// Loop contracts along runs (`k = 0`): the contract run of a segment, the head, the latch.
#[path = "watched_kcontractr.rs"]
pub mod watched_kcontractr;

/// Loop contracts with exposure slots (`k >= 1`): one event of the contract run.
#[path = "watched_kcontract6.rs"]
pub mod watched_kcontract6;

/// The virtual run of a contract check with exposure slots: its tree, equal but for exposures.
#[path = "watched_kvirt.rs"]
pub mod watched_kvirt;

/// Two instances that differ only in their exposure slots: the same `W`, `T` and verdicts.
#[path = "watched_kwt.rs"]
pub mod watched_kwt;

/// Loop contracts with exposure slots (`k >= 1`) along runs.
#[path = "watched_kcontract6r.rs"]
pub mod watched_kcontract6r;

/// The frame model: calls and returns, from which A5, L2 and L4 follow.
#[path = "watched_kframes.rs"]
pub mod watched_kframes;

/// Several loops and nested loops.
#[path = "watched_kloops.rs"]
pub mod watched_kloops;

/// Several loops and nested loops, along the check's paths.
#[path = "watched_kloopsr.rs"]
pub mod watched_kloopsr;

/// Several loops and nested loops with exposure slots.
#[path = "watched_kloops6.rs"]
pub mod watched_kloops6;

/// What a path of the check through several loops knows and sees, and the plan of heads.
#[path = "watched_kpath6.rs"]
pub mod watched_kpath6;

/// Theorem 19's instance on a path's virtual run.
#[path = "watched_kinst6.rs"]
pub mod watched_kinst6;

/// The check's paths through several loops with exposure slots, and their events.
#[path = "watched_kmulti6.rs"]
pub mod watched_kmulti6;

/// A segment of such a path, and the goals it reaches.
#[path = "watched_kmulti6s.rs"]
pub mod watched_kmulti6s;

/// The case analysis along the plan.
#[path = "watched_kmulti6r.rs"]
pub mod watched_kmulti6r;

/// Theorem 26: several loops and nested loops with exposure slots.
#[path = "watched_kmulti6t.rs"]
pub mod watched_kmulti6t;

/// Theorem 27: one loop, as CBMC runs the check (its first iteration, then the checked one).
#[path = "watched_kdfcc.rs"]
pub mod watched_kdfcc;

/// Several loops and nested loops as CBMC runs the check: the paths.
#[path = "watched_kdfccm.rs"]
pub mod watched_kdfccm;

/// Several loops and nested loops as CBMC runs the check: the case analysis and theorem 28.
#[path = "watched_kdfccr.rs"]
pub mod watched_kdfccr;

/// The exposure bookkeeping, and the exposures after a loop head.
#[path = "watched_kbook.rs"]
pub mod watched_kbook;

/// Several loops and nested loops with exposure slots as CBMC runs the check: the paths.
#[path = "watched_kdfcc6m.rs"]
pub mod watched_kdfcc6m;

/// Several loops and nested loops with exposure slots as CBMC runs the check: the base passes.
#[path = "watched_kdfcc6b.rs"]
pub mod watched_kdfcc6b;

/// Several loops and nested loops with exposure slots as CBMC runs the check: the case analysis.
#[path = "watched_kdfcc6r.rs"]
pub mod watched_kdfcc6r;

/// Theorem 29: several loops and nested loops with exposure slots, as CBMC runs the check.
#[path = "watched_kdfcc6t.rs"]
pub mod watched_kdfcc6t;

/// Loops with contracts in runs with pointers created from integers: the check's step after a
/// loop head and its relation to the instance.
#[path = "watched_kint.rs"]
pub mod watched_kint;

/// Loops with contracts in runs with pointers created from integers: the events after a head.
#[path = "watched_kintev.rs"]
pub mod watched_kintev;
#[path = "watched_kintnb.rs"]
pub mod watched_kintnb;
#[path = "watched_kintst.rs"]
pub mod watched_kintst;
#[path = "watched_kinth.rs"]
pub mod watched_kinth;
#[path = "watched_kintp.rs"]
pub mod watched_kintp;
#[path = "watched_kintr.rs"]
pub mod watched_kintr;

/// The roots of a loop with a contract as the wrappers compute them: every head of one loop
/// execution uses the same roots on the slots its snapshot filled.
#[path = "watched_kroots.rs"]
pub mod watched_kroots;

/// The loop's values: the program's state at the heads of a run's loop executions, and the
/// havoc of CBMC's encoding of a loop contract (the checked iteration).
#[path = "watched_kvals.rs"]
pub mod watched_kvals;

/// Part A for the mask code (`kani_aliasing_watched_monitor_m!`, Kani's default) and for the
/// boolean `k`-slot code (`kani_aliasing_watched_monitor_k!`), with the `verus_spec` attributes
/// in those files.
#[path = "watched_impl_m.rs"]
pub mod watched_impl_m;

#[path = "watched_impl_k.rs"]
pub mod watched_impl_k;

/// Footprint stubs are sound: the theorem that lets Kani rely on footprint stubs.
#[path = "watched_stub.rs"]
pub mod watched_stub;

/// The proof's own call against the harness's state, a stub inside a footprint proof, the glue.
#[path = "watched_stub_own_call.rs"]
pub mod watched_stub_own_call;

/// The proof's harness after the call: the restore and the post mode.
#[path = "watched_stub_after_call.rs"]
pub mod watched_stub_after_call;

/// The stub theorem from any reachable configuration, recursion, and loops that carry pointers.
#[path = "watched_stub_rec.rs"]
pub mod watched_stub_rec;

/// Keeps in the stub theorem (`theorem_stub_sound_k`).
#[path = "watched_stub_keep.rs"]
pub mod watched_stub_keep;

/// `same(ret...)` keeps in the stub theorem (`theorem_stub_sound_s`).
#[path = "watched_stub_same.rs"]
pub mod watched_stub_same;

/// Static sources in the stub theorem (`theorem_stub_sound_r`).
#[path = "watched_stub_static.rs"]
pub mod watched_stub_static;

/// `same(ret...)` keeps with static sources (`theorem_stub_sound_s_r`).
#[path = "watched_stub_same_r.rs"]
pub mod watched_stub_same_r;

/// Keeps with `frees` items (`theorem_stub_sound_k_d`).
#[path = "watched_stub_keep_d.rs"]
pub mod watched_stub_keep_d;

/// `frees` items in the stub theorem.
#[path = "watched_stub_frees.rs"]
pub mod watched_stub_frees;

/// An argument retagged at the entry whose tag the proof keeps unknown, and the entry-retag rule.
#[path = "watched_stub_entry.rs"]
pub mod watched_stub_entry;

/// The hypothesis of `theorem_loop_head_link` and `theorem_loop_head_link_kept` on protector variables at a head.
#[path = "watched_stub_head.rs"]
pub mod watched_stub_head;

/// The clauses a loop head assumes besides the roots relation and `known`, carried from the latch
/// to the head's view of the real state.
#[path = "watched_stub_head_clauses.rs"]
pub mod watched_stub_head_clauses;

/// A footprint proof's end check after a loop with a contract in the body.
#[path = "watched_stub_loop_end.rs"]
pub mod watched_stub_loop_end;

/// `kani::alias::on_path` in loop invariants: the head's choice without a `W` no pointer of the view
/// reaches.
#[path = "watched_stub_on_path.rs"]
pub mod watched_stub_on_path;

/// Footprint proofs at a tracked byte in read-only memory: the caller with no tracked borrow.
#[path = "watched_stub_ro.rs"]
pub mod watched_stub_ro;

/// `kani::alias` predicates in loop invariants: the head's assumption keeps the real run.
#[path = "watched_stub_alias.rs"]
pub mod watched_stub_alias;

/// The proof's harness after any number of top-level calls; recursion: any inner calls per frame.
#[path = "watched_stub_n.rs"]
pub mod watched_stub_n;

/// Keeps with recursion: an inner stub with keeps replaced by its body inside the outer proof.
#[path = "watched_stub_rec_k.rs"]
pub mod watched_stub_rec_k;

/// Static sources with recursion: each frame's obligation over the runs with the static's root.
#[path = "watched_stub_rec_r.rs"]
pub mod watched_stub_rec_r;

/// Several footprint stubs in one harness, replaced in program order.
#[path = "watched_stub_multi.rs"]
pub mod watched_stub_multi;

/// Allocation extents at a footprint stub's call: the placements the generated pointer harness runs.
#[path = "watched_stub_extent.rs"]
pub mod watched_stub_extent;

/// What a footprint function's body can observe of the tracked allocation: the pointers into it
/// that a run of the body can hold derive from the call's.
#[path = "watched_stub_closed.rs"]
pub mod watched_stub_closed;

/// What the body can observe at a call inside a footprint proof: the proof's own frames' locals,
/// which hold the call's arguments, are out of its reach.
#[path = "watched_stub_closed_m.rs"]
pub mod watched_stub_closed_m;

/// The global case of what the body can observe: a body that reaches the tracked byte through
/// its allocation's root, as a static's name gives it, fails its proof.
#[path = "watched_stub_root.rs"]
pub mod watched_stub_root;

/// That theorem for the code's `k`-slot monitor: its events are the model's steps.
#[path = "watched_stub_kcode.rs"]
pub mod watched_stub_kcode;

/// Keeps in that theorem: the code's keep is the model's.
#[path = "watched_stub_kkeep.rs"]
pub mod watched_stub_kkeep;

/// The slots' ancestors are closed under ancestors in every state of the `k`-slot code's run.
#[path = "watched_stub_anc.rs"]
pub mod watched_stub_anc;

/// That theorem for the mask code Kani runs: its events are the `k`-slot monitor's on the view.
/// Needs the mask code's annotations (`--cfg watched_annot`).
#[cfg(watched_annot)]
#[path = "watched_stub_mcode.rs"]
pub mod watched_stub_mcode;

/// The code of footprint contracts against that theorem's model. Needs the mask code's
/// annotations (`--cfg watched_annot`) and those of `aliasing_footprint_monitor.rs`
/// (`--cfg fp_annot`): see README.md.
#[cfg(all(watched_annot, fp_annot))]
#[path = "watched_stub_code.rs"]
pub mod watched_stub_code;

/// The footprint part of a loop head against the model's head: its three functions produce every
/// choice the model allows. Needs `--cfg watched_annot` and `--cfg fp_annot`.
#[cfg(all(watched_annot, fp_annot))]
#[path = "watched_stub_head_code.rs"]
pub mod watched_stub_head_code;

/// The code's clauses of a loop that carries pointers against the model's. Needs
/// `--cfg watched_annot` and `--cfg fp_annot`.
#[cfg(all(watched_annot, fp_annot))]
#[path = "watched_stub_clause_code.rs"]
pub mod watched_stub_clause_code;

/// Theorem 19 for the mask code (`theorem_mcomplete`), with `--cfg watched_annot`.
#[cfg(watched_annot)]
#[path = "watched_mcomplete.rs"]
pub mod watched_mcomplete;

use tree::*;

verus! {

// =============================================================================================
// Part 1. Runs of the tree semantics
// =============================================================================================

/// A pointer in an event: a tag of the trees at the tracked location, a pointer created from an
/// integer (Kani's `EXPOSED_TAG`), or a pointer whose tag the checks lost (`UNKNOWN_TAG`).
pub enum TPtr {
    Tag(nat),
    Int,
    Unknown,
}

/// The arguments of `monitor_new_borrow`.
pub struct Retag {
    pub covers: bool,
    pub in_cell: bool,
    pub freeze: bool,
    pub is_shared: bool,
    pub is_protected: bool,
    pub is_strong: bool,
}

/// The events of a run at the tracked location, as the instrumentation emits them.
pub enum TEv {
    /// A reference created from a pointer. When its permission at the location is initialized
    /// (the location is in its range, and not in a shared reference's `UnsafeCell`), the event
    /// starts with the read access through the parent that creating a reference performs
    /// (`check_aliasing.rs`, `reborrow`, emits it right before `aliasing_new_borrow`).
    Retag(TPtr, Retag),
    /// A read (`false`) or a write (`true`) of the location through a pointer.
    Access(TPtr, bool),
    /// The end of the protector of a tag: Miri's protector end access, then the tag is no
    /// longer protected (`monitor_end_protector`, then `monitor_return`).
    EndProt(nat),
    /// Deallocating the location through a pointer.
    Dealloc(TPtr),
    /// Exposing a pointer.
    Expose(TPtr),
}

/// The result of an event: the next state, undefined behavior, or a case the checks do not
/// decide (they fail as unsupported).
pub enum Out {
    Ok(AbsState),
    Ub,
    Unsup,
}

pub open spec fn opt_out(o: Option<AbsState>) -> Out {
    match o {
        Some(b) => Out::Ok(b),
        None => Out::Ub,
    }
}

/// The new tag is a shared reference to the bytes of an `UnsafeCell` (Miri's `Cell`).
pub open spec fn new_is_cell(g: Retag) -> bool {
    g.is_shared && (if g.covers { g.in_cell } else { !g.freeze })
}

/// Every tag takes its transition for an access whose local tags are `l` and foreign tags `f`,
/// or the access is undefined behavior (`apply_refines`).
#[verifier::opaque]
pub open spec fn tapply(a: AbsState, l: ISet<nat>, f: ISet<nat>, is_write: bool) -> Option<AbsState> {
    if forall|t: nat| t < a.count ==> (#[trigger] apply_step(a, l, f, t, is_write)) is Some {
        Some(AbsState {
            count: a.count,
            nodes: IMap::new(|t: nat| t < a.count, |t: nat| apply_step(a, l, f, t, is_write)->Some_0),
            unknown_exposed: a.unknown_exposed,
        })
    } else {
        None
    }
}

pub open spec fn set_node(a: AbsState, t: nat, n: Node) -> AbsState {
    AbsState { nodes: a.nodes.insert(t, n), ..a }
}

pub open spec fn add_node(a: AbsState, n: Node) -> AbsState {
    AbsState { count: a.count + 1, nodes: a.nodes.insert(a.count, n), ..a }
}

/// An access through a pointer (`access_refines`, `wildcard_refines`, with the decided result).
pub open spec fn tree_access(a: AbsState, p: TPtr, is_write: bool) -> Out {
    match p {
        TPtr::Unknown => Out::Unsup,
        TPtr::Int => tree_wild(a, None, is_write),
        TPtr::Tag(e) => if e >= a.count {
            Out::Unsup
        } else if a.nodes[eff(a, e)].main {
            opt_out(tapply(a, local_set(a, eff(a, e)), foreign_set(a, eff(a, e)), is_write))
        } else {
            tree_wild(a, Some(eff(a, e)), is_write)
        },
    }
}

/// An access with a wildcard part: through a pointer created from an integer (`src` is `None`),
/// or through a tag `x` of a wildcard tree, whose own tree sees a normal access.
#[verifier::opaque]
pub open spec fn tree_wild(a: AbsState, src: Option<nat>, is_write: bool) -> Out {
    if a.unknown_exposed {
        Out::Unsup
    } else {
        match src {
            None => {
                let (wc, wl, wf) = wild_access(a, ISet::empty(), None, is_write);
                if wc != ACCESS_OK { Out::Ub } else { opt_out(tapply(a, wl, wf, is_write)) }
            },
            Some(x) => {
                let r = lowest(a, x);
                let own = tree_set(a, r);
                let (wc, wl, wf) = wild_access(a, own, Some(r), is_write);
                if wc != ACCESS_OK {
                    Out::Ub
                } else {
                    opt_out(tapply(a, local_set(a, x).union(wl), ISet::new(|t: nat|
                        own.contains(t) && !a.nodes[x].ancestors.contains(t) && !a.nodes[t].cell)
                        .union(wf), is_write))
                }
            },
        }
    }
}

/// The node of a new tag `n` created from `parent` (`None`: a pointer created from an integer,
/// which starts a wildcard tree): `retag_node`, with the parent given explicitly.
pub open spec fn new_node(a: AbsState, parent: Option<nat>, n: nat, g: Retag) -> Node {
    let cellish = if g.covers { g.in_cell } else { !g.freeze };
    let is_cell = g.is_shared && cellish;
    Node {
        ancestors: match parent {
            Some(q) => a.nodes[q].ancestors.insert(n),
            None => ISet::empty().insert(n),
        },
        main: match parent {
            Some(q) => a.nodes[q].main,
            None => false,
        },
        perm: if g.is_shared && !is_cell {
            Perm::Frozen
        } else {
            Perm::Reserved { conflicted: false, interior: !g.is_shared && cellish && !g.is_protected }
        },
        protected: g.is_protected && !is_cell,
        strong: g.is_protected && g.is_strong && !is_cell,
        initialized: g.covers && !is_cell,
        cell: is_cell,
        alias: if is_cell {
            match parent {
                Some(q) => eff(a, q),
                None => n,
            }
        } else {
            n
        },
        exposed: false,
        stored: false,
    }
}

/// The tag a retag creates (`retag_spec`): none from an unknown parent, nor for a `Cell` from a
/// pointer created from an integer (the new pointer then has the unknown tag).
pub open spec fn tree_new_tag(b: AbsState, parent: TPtr, g: Retag) -> AbsState {
    match parent {
        TPtr::Tag(q) => if q < b.count { add_node(b, new_node(b, Some(q), b.count, g)) } else { b },
        TPtr::Int => if new_is_cell(g) { b } else { add_node(b, new_node(b, None, b.count, g)) },
        TPtr::Unknown => b,
    }
}

pub open spec fn tree_retag(a: AbsState, parent: TPtr, g: Retag) -> Out {
    let r = if g.covers && !new_is_cell(g) { tree_access(a, parent, false) } else { Out::Ok(a) };
    match r {
        Out::Ok(b) => Out::Ok(tree_new_tag(b, parent, g)),
        o => o,
    }
}

/// The protector end access happens (`end_protector_refines`).
pub open spec fn end_cond(n: Node) -> bool {
    n.protected && n.initialized && n.perm != Perm::Disabled && !n.cell
}

/// The tags that see the protector end access of `p` as foreign (`end_protector_refines`).
#[verifier::opaque]
pub open spec fn end_foreign(a: AbsState, p: nat) -> ISet<nat> {
    ISet::new(|t: nat| t < a.count && !a.nodes[p].ancestors.contains(t) && !desc_of(a, p, t)
        && !a.nodes[t].cell && !end_skipped(a, p, t))
}

pub open spec fn tree_end(a: AbsState, p: nat) -> Out {
    if p >= a.count {
        Out::Ok(a)
    } else if !end_cond(a.nodes[p]) {
        Out::Ok(set_node(a, p, unprotect(a.nodes[p])))
    } else if !a.nodes[p].main {
        Out::Unsup
    } else {
        match tapply(a, local_set(a, p), end_foreign(a, p), a.nodes[p].perm == Perm::Active) {
            Some(b) => Out::Ok(set_node(b, p, unprotect(b.nodes[p]))),
            None => Out::Ub,
        }
    }
}

/// A write access, then undefined behavior if a strongly protected tag is initialized
/// (`dealloc_refines`).
pub open spec fn tree_dealloc(a: AbsState, p: TPtr) -> Out {
    match tree_access(a, p, true) {
        Out::Ok(m) => if strong_ub(m) { Out::Ub } else { Out::Ok(m) },
        o => o,
    }
}

/// `expose_spec`: the pointer's own tag is exposed, a `Cell`'s too.
pub open spec fn tree_expose(a: AbsState, p: TPtr) -> Out {
    match p {
        TPtr::Tag(e) => if e < a.count {
            Out::Ok(set_node(a, e, Node { exposed: true, ..a.nodes[e] }))
        } else {
            Out::Ok(AbsState { unknown_exposed: true, ..a })
        },
        TPtr::Int => Out::Ok(a),
        TPtr::Unknown => Out::Ok(AbsState { unknown_exposed: true, ..a }),
    }
}

pub open spec fn tree_step(a: AbsState, ev: TEv) -> Out {
    match ev {
        TEv::Retag(p, g) => tree_retag(a, p, g),
        TEv::Access(p, w) => tree_access(a, p, w),
        TEv::EndProt(t) => tree_end(a, t),
        TEv::Dealloc(p) => tree_dealloc(a, p),
        TEv::Expose(p) => tree_expose(a, p),
    }
}

/// The allocation's root tag (`initial_spec`).
pub open spec fn root_node() -> Node {
    Node {
        ancestors: ISet::empty().insert(0),
        main: true,
        perm: Perm::Active,
        protected: false,
        strong: false,
        initialized: true,
        cell: false,
        alias: 0,
        exposed: false,
        stored: false,
    }
}

pub open spec fn tree_init() -> AbsState {
    AbsState { count: 1, nodes: IMap::empty().insert(0nat, root_node()), unknown_exposed: false }
}

/// The run of a sequence of events, stopped at the first one that is not `Ok`.
pub open spec fn tree_run(evs: Seq<TEv>) -> Out
    decreases evs.len(),
{
    if evs.len() == 0 {
        Out::Ok(tree_init())
    } else {
        match tree_run(evs.drop_last()) {
            Out::Ok(a) => tree_step(a, evs.last()),
            o => o,
        }
    }
}

// =============================================================================================
// Part 2. The watched-tag monitor
// =============================================================================================

/// The state of one tag at the location: a node without its place in the tree.
pub struct WNode {
    pub perm: Perm,
    pub protected: bool,
    pub strong: bool,
    pub initialized: bool,
    pub cell: bool,
}

pub open spec fn of_node(n: Node) -> WNode {
    WNode { perm: n.perm, protected: n.protected, strong: n.strong, initialized: n.initialized,
        cell: n.cell }
}

pub open spec fn as_node(n: WNode) -> Node {
    Node { ancestors: ISet::empty(), main: true, perm: n.perm, protected: n.protected,
        strong: n.strong, initialized: n.initialized, cell: n.cell, alias: 0, exposed: false,
        stored: false }
}

/// Miri's transitions (`local_step`, `foreign_step`, `unprotect`) on one tag.
pub open spec fn w_local(n: WNode, is_write: bool) -> Option<WNode> {
    match local_step(as_node(n), is_write) {
        Some(m) => Some(of_node(m)),
        None => None,
    }
}

pub open spec fn w_foreign(n: WNode, is_write: bool) -> Option<WNode> {
    match foreign_step(as_node(n), is_write) {
        Some(m) => Some(of_node(m)),
        None => None,
    }
}

pub open spec fn w_unprotect(n: WNode) -> WNode {
    of_node(unprotect(as_node(n)))
}

/// The effect of an access on the watched tag: local if the access is through a pointer below
/// it, foreign otherwise. A `Cell` is not affected by any access.
pub open spec fn w_step(n: WNode, below: bool, is_write: bool) -> Option<WNode> {
    if n.cell { Some(n) } else if below { w_local(n, is_write) } else { w_foreign(n, is_write) }
}

/// What was done through the watched protected tag `t` while it is protected.
pub enum Summ {
    /// Not initialized: no access through it, and its retag did not initialize it.
    Nothing,
    /// Initialized, never written.
    Read,
    /// Written.
    Written,
}

pub enum TSlot {
    /// `t` is not chosen yet: its latch is open.
    NotYet,
    /// `t` is chosen and protected: the summary, and whether it is in the allocation's tree.
    Open(Summ, bool),
    /// `t` is chosen and not protected (any more).
    Closed,
}

/// What a pointer carries: `w` is above it (its tag is `w` or below `w`), `t` is above it, and
/// its tag is in a wildcard tree (it comes from a pointer created from an integer).
pub struct WBits {
    pub w: bool,
    pub t: bool,
    pub wild: bool,
}

pub enum WPtr {
    Bits(WBits),
    Int,
    Unknown,
}

pub struct WMon {
    /// The watched tag's state at the location; `None`: not chosen yet (its latch is open).
    pub w: Option<WNode>,
    /// `w` is in the allocation's tree.
    pub w_main: bool,
    /// `t` is a strict ancestor of `w`.
    pub w_under_t: bool,
    pub t: TSlot,
    /// Some pointer was exposed.
    pub exposed: bool,
}

pub enum WOut {
    Ok(WMon),
    Ub,
    Unsup,
}

pub open spec fn summ_step(s: Summ, is_write: bool) -> Summ {
    if is_write { Summ::Written } else if s is Nothing { Summ::Read } else { s }
}

pub open spec fn t_after(t: TSlot, below: bool, is_write: bool) -> TSlot {
    match t {
        TSlot::Open(s, main) => if below { TSlot::Open(summ_step(s, is_write), main) } else { t },
        _ => t,
    }
}

/// An access that is a wildcard access to the allocation's tree (through a pointer created from
/// an integer, or from a wildcard tree): undefined behavior if nothing was exposed, as no tag
/// can then be its source; otherwise the monitor cannot decide it (see the report).
pub open spec fn wm_wild(m: WMon) -> WOut {
    if m.exposed { WOut::Unsup } else { WOut::Ub }
}

pub open spec fn wm_access(m: WMon, p: WPtr, is_write: bool) -> WOut {
    match p {
        WPtr::Unknown => WOut::Unsup,
        WPtr::Int => wm_wild(m),
        WPtr::Bits(b) => if b.wild {
            wm_wild(m)
        } else {
            match m.w {
                None => WOut::Ok(WMon { t: t_after(m.t, b.t, is_write), ..m }),
                Some(n) => match w_step(n, b.w, is_write) {
                    Some(n2) => WOut::Ok(WMon { w: Some(n2), t: t_after(m.t, b.t, is_write), ..m }),
                    None => WOut::Ub,
                },
            }
        },
    }
}

/// The state of a new tag at the location (`retag_node`, without the tree).
pub open spec fn new_wnode(g: Retag) -> WNode {
    let cellish = if g.covers { g.in_cell } else { !g.freeze };
    let is_cell = g.is_shared && cellish;
    WNode {
        perm: if g.is_shared && !is_cell {
            Perm::Frozen
        } else {
            Perm::Reserved { conflicted: false, interior: !g.is_shared && cellish && !g.is_protected }
        },
        protected: g.is_protected && !is_cell,
        strong: g.is_protected && g.is_strong && !is_cell,
        initialized: g.covers && !is_cell,
        cell: is_cell,
    }
}

/// A new tag, from a pointer with the bits `pb`. `pick_w`, `pick_t`: the nondeterministic choices
/// to watch it as `w`, as `t`, which only count while the latch is open.
pub open spec fn wm_pick(m: WMon, pb: WBits, g: Retag, pick_w: bool, pick_t: bool) -> (WMon, WBits) {
    let pw = pick_w && m.w is None;
    let pt = pick_t && m.t is NotYet;
    let nd = new_wnode(g);
    (WMon {
        w: if pw { Some(nd) } else { m.w },
        w_main: if pw { !pb.wild } else { m.w_main },
        w_under_t: if pw { !pt && pb.t } else { m.w_under_t },
        t: if pt {
            if nd.protected {
                TSlot::Open(if nd.initialized { Summ::Read } else { Summ::Nothing }, !pb.wild)
            } else {
                TSlot::Closed
            }
        } else {
            m.t
        },
        exposed: m.exposed,
    }, WBits { w: pb.w || pw, t: pb.t || pt, wild: pb.wild })
}

pub open spec fn wm_new(m: WMon, parent: WPtr, g: Retag, pick_w: bool, pick_t: bool) -> (WMon, WPtr) {
    match parent {
        WPtr::Unknown => (m, WPtr::Unknown),
        WPtr::Int => if new_is_cell(g) {
            (m, WPtr::Unknown)
        } else {
            let (m2, b) = wm_pick(m, WBits { w: false, t: false, wild: true }, g, pick_w, pick_t);
            (m2, WPtr::Bits(b))
        },
        WPtr::Bits(pb) => {
            let (m2, b) = wm_pick(m, pb, g, pick_w, pick_t);
            (m2, WPtr::Bits(b))
        },
    }
}

/// A retag: the read access through the parent, then the new tag and the bits of its pointer.
pub open spec fn wm_retag(m: WMon, parent: WPtr, g: Retag, pick_w: bool, pick_t: bool) -> (WOut, WPtr) {
    let r = if g.covers && !new_is_cell(g) { wm_access(m, parent, false) } else { WOut::Ok(m) };
    match r {
        WOut::Ok(m1) => {
            let (m2, np) = wm_new(m1, parent, g, pick_w, pick_t);
            (WOut::Ok(m2), np)
        },
        WOut::Ub => (WOut::Ub, WPtr::Unknown),
        WOut::Unsup => (WOut::Unsup, WPtr::Unknown),
    }
}

/// Miri's protector end access of `t`, when `t`'s protector ends and `t` is initialized: a
/// write if `t` was written and a read otherwise. It is local for `w` if `w` is above `t` (it
/// then does not change `w`, `lemma_dmg_local_noop`), none if `w` is below `t`, foreign
/// otherwise. `b`: the bits of `t`'s pointer.
pub open spec fn wm_end_access(m: WMon, b: WBits, is_t: bool) -> WOut {
    if is_t && m.t is Open && !(m.t->Open_0 is Nothing) {
        if !m.t->Open_1 {
            WOut::Unsup
        } else if m.w is None || m.w_under_t {
            WOut::Ok(m)
        } else if !b.w && !m.w_main && m.exposed {
            WOut::Unsup
        } else {
            match w_step(m.w->Some_0, b.w, m.t->Open_0 is Written) {
                Some(n) => WOut::Ok(WMon { w: Some(n), ..m }),
                None => WOut::Ub,
            }
        }
    } else {
        WOut::Ok(m)
    }
}

/// The watched tags whose protector ends are no longer protected.
pub open spec fn wm_unprot(m: WMon, is_w: bool, is_t: bool) -> WMon {
    WMon {
        w: if is_w {
            match m.w {
                Some(n) => Some(w_unprotect(n)),
                None => None,
            }
        } else {
            m.w
        },
        t: if is_t && m.t is Open { TSlot::Closed } else { m.t },
        ..m
    }
}

/// The protector of a pointer with the bits `b` ends. `is_w`, `is_t`: its retag chose it as
/// `w`, as `t` (the instrumentation keeps this with the protected argument).
pub open spec fn wm_end(m: WMon, b: WBits, is_w: bool, is_t: bool) -> WOut {
    match wm_end_access(m, b, is_t) {
        WOut::Ok(m1) => WOut::Ok(wm_unprot(m1, is_w, is_t)),
        o => o,
    }
}

/// A strongly protected, initialized tag: deallocating is undefined behavior.
pub open spec fn strong_init(n: WNode) -> bool {
    n.protected && n.strong && n.initialized && !n.cell
}

pub open spec fn wm_dealloc(m: WMon, p: WPtr) -> WOut {
    match wm_access(m, p, true) {
        WOut::Ok(m1) => if m1.w is Some && strong_init(m1.w->Some_0) { WOut::Ub } else { WOut::Ok(m1) },
        o => o,
    }
}

pub open spec fn wm_expose(m: WMon, p: WPtr) -> WMon {
    match p {
        WPtr::Int => m,
        _ => WMon { exposed: true, ..m },
    }
}

// =============================================================================================
// Part 3. The driver: the same run, with the bits each pointer carries
// =============================================================================================

/// The monitor, the bits of the pointers of each tag, and (ghost) the tags chosen as `w` and
/// `t`. The instrumentation keeps the bits with the pointers, and for each protected argument
/// whether its retag chose it; tag numbers exist only here, to state the theorem.
pub struct WDrv {
    pub m: WMon,
    pub bits: Seq<WBits>,
    pub wtag: Option<nat>,
    pub ttag: Option<nat>,
}

pub enum DOut {
    Ok(WDrv),
    Ub,
    Unsup,
}

pub open spec fn wptr(d: WDrv, p: TPtr) -> WPtr {
    match p {
        TPtr::Tag(e) => if e < d.bits.len() { WPtr::Bits(d.bits[e as int]) } else { WPtr::Unknown },
        TPtr::Int => WPtr::Int,
        TPtr::Unknown => WPtr::Unknown,
    }
}

pub open spec fn lift(o: WOut, d: WDrv) -> DOut {
    match o {
        WOut::Ok(m) => DOut::Ok(WDrv { m, ..d }),
        WOut::Ub => DOut::Ub,
        WOut::Unsup => DOut::Unsup,
    }
}

/// `pw(n)`, `pt(n)`: the choices made at the retag that creates tag `n`.
pub open spec fn drv_retag(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, d: WDrv, p: TPtr,
    g: Retag) -> DOut
{
    let n = d.bits.len();
    let (o, np) = wm_retag(d.m, wptr(d, p), g, pw(n), pt(n));
    match o {
        WOut::Ok(m) => match np {
            WPtr::Bits(b) => DOut::Ok(WDrv {
                m,
                bits: d.bits.push(b),
                wtag: if d.m.w is None && m.w is Some { Some(n) } else { d.wtag },
                ttag: if d.m.t is NotYet && !(m.t is NotYet) { Some(n) } else { d.ttag },
            }),
            _ => DOut::Ok(WDrv { m, ..d }),
        },
        WOut::Ub => DOut::Ub,
        WOut::Unsup => DOut::Unsup,
    }
}

pub open spec fn drv_step(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, d: WDrv, ev: TEv)
    -> DOut
{
    match ev {
        TEv::Retag(p, g) => drv_retag(pw, pt, d, p, g),
        TEv::Access(p, w) => lift(wm_access(d.m, wptr(d, p), w), d),
        TEv::EndProt(t) => if t < d.bits.len() {
            lift(wm_end(d.m, d.bits[t as int], d.wtag == Some(t), d.ttag == Some(t)), d)
        } else {
            DOut::Ok(d)
        },
        TEv::Dealloc(p) => lift(wm_dealloc(d.m, wptr(d, p)), d),
        TEv::Expose(p) => DOut::Ok(WDrv { m: wm_expose(d.m, wptr(d, p)), ..d }),
    }
}

/// The allocation's root tag, tag 0, may be chosen too.
pub open spec fn drv_init(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool) -> WDrv {
    WDrv {
        m: WMon {
            w: if pw(0) { Some(of_node(root_node())) } else { None },
            w_main: true,
            w_under_t: false,
            t: if pt(0) { TSlot::Closed } else { TSlot::NotYet },
            exposed: false,
        },
        bits: seq![WBits { w: pw(0), t: pt(0), wild: false }],
        wtag: if pw(0) { Some(0) } else { None },
        ttag: if pt(0) { Some(0) } else { None },
    }
}

pub open spec fn drv_run(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, evs: Seq<TEv>) -> DOut
    decreases evs.len(),
{
    if evs.len() == 0 {
        DOut::Ok(drv_init(pw, pt))
    } else {
        match drv_run(pw, pt, evs.drop_last()) {
            DOut::Ok(d) => drv_step(pw, pt, d, evs.last()),
            o => o,
        }
    }
}

/// The choice that watches tag `w`: the retag that creates `w` picks it.
pub open spec fn fixed(w: nat) -> spec_fn(nat) -> bool {
    |n: nat| n == w
}

pub open spec fn tree_ok(evs: Seq<TEv>) -> bool {
    tree_run(evs) is Ok
}

pub open spec fn drv_ok(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, evs: Seq<TEv>) -> bool {
    drv_run(pw, pt, evs) is Ok
}


// =============================================================================================
// Part 4. One tag: the damage order and the per-tag facts
// =============================================================================================

/// Miri's invariants of one tag (as `monitor_wf` states them per bit).
pub open spec fn wn_ok(n: WNode) -> bool {
    &&& n.perm == Perm::Active ==> n.initialized
    &&& (n.perm matches Perm::Reserved { conflicted: true, .. }) ==> n.protected
    &&& (n.perm matches Perm::Reserved { interior: true, .. }) ==> !n.protected
    &&& n.protected && n.initialized ==> n.perm != Perm::Disabled
    &&& n.strong ==> n.protected
    &&& n.cell ==> !n.protected
}

pub open spec fn node_ok(n: Node) -> bool {
    wn_ok(of_node(n))
}

/// `r` is `s` with fewer foreign accesses applied: the watched monitor skips the protector end
/// accesses of the tags it does not watch, and they only restrict a tag more.
pub open spec fn dmg_le(r: WNode, s: WNode) -> bool {
    &&& r.protected == s.protected
    &&& r.strong == s.strong
    &&& r.initialized == s.initialized
    &&& r.cell == s.cell
    &&& (r.perm == s.perm
        || (s.perm == Perm::Disabled && !(s.protected && s.initialized))
        || (r.perm == Perm::Active && s.perm == Perm::Frozen && !s.protected)
        || (s.protected && r.perm == (Perm::Reserved { conflicted: false, interior: false })
            && s.perm == (Perm::Reserved { conflicted: true, interior: false })))
}

pub proof fn lemma_dmg_refl(r: WNode)
    ensures dmg_le(r, r),
{
}

pub proof fn lemma_of_local(s: Node, wr: bool)
    ensures
        (local_step(s, wr) is Some) == (w_local(of_node(s), wr) is Some),
        local_step(s, wr) is Some ==> of_node(local_step(s, wr)->Some_0) == w_local(of_node(s),
            wr)->Some_0,
{
}

pub proof fn lemma_of_foreign(s: Node, wr: bool)
    ensures
        (foreign_step(s, wr) is Some) == (w_foreign(of_node(s), wr) is Some),
        foreign_step(s, wr) is Some ==> of_node(foreign_step(s, wr)->Some_0) == w_foreign(
            of_node(s), wr)->Some_0,
{
}

pub proof fn lemma_of_unprotect(s: Node)
    ensures of_node(unprotect(s)) == w_unprotect(of_node(s)),
{
}

/// A transition the tree takes, the watched monitor takes too, and the order is kept.
pub proof fn lemma_dmg_local(r: WNode, s: WNode, wr: bool)
    requires dmg_le(r, s), w_local(s, wr) is Some,
    ensures w_local(r, wr) is Some, dmg_le(w_local(r, wr)->Some_0, w_local(s, wr)->Some_0),
{
}

pub proof fn lemma_dmg_foreign(r: WNode, s: WNode, wr: bool)
    requires dmg_le(r, s), w_foreign(s, wr) is Some,
    ensures w_foreign(r, wr) is Some, dmg_le(w_foreign(r, wr)->Some_0, w_foreign(s, wr)->Some_0),
{
}

pub proof fn lemma_dmg_step(r: WNode, s: WNode, below: bool, wr: bool)
    requires dmg_le(r, s), w_step(s, below, wr) is Some,
    ensures w_step(r, below, wr) is Some, dmg_le(w_step(r, below, wr)->Some_0, w_step(s, below,
        wr)->Some_0),
{
    if !s.cell {
        if below { lemma_dmg_local(r, s, wr); } else { lemma_dmg_foreign(r, s, wr); }
    }
}

/// A foreign access the tree rejects, the watched monitor rejects.
pub proof fn lemma_dmg_foreign_none(r: WNode, s: WNode, wr: bool)
    requires dmg_le(r, s), w_foreign(s, wr) is None,
    ensures w_foreign(r, wr) is None,
{
}

/// Skipping a foreign access keeps the order.
pub proof fn lemma_dmg_skip(r: WNode, s: WNode, wr: bool)
    requires dmg_le(r, s), wn_ok(s), w_foreign(s, wr) is Some,
    ensures dmg_le(r, w_foreign(s, wr)->Some_0),
{
}

/// A foreign access that changes the tree's tag gives the same tag from any tag below it in the
/// order.
pub proof fn lemma_dmg_switch(r: WNode, s: WNode, wr: bool)
    requires dmg_le(r, s), w_foreign(s, wr) is Some, w_foreign(s, wr)->Some_0 != s,
    ensures w_foreign(r, wr) is Some, w_foreign(r, wr)->Some_0 == w_foreign(s, wr)->Some_0,
{
}

pub proof fn lemma_dmg_unprotect(r: WNode, s: WNode)
    requires dmg_le(r, s),
    ensures dmg_le(w_unprotect(r), w_unprotect(s)),
{
}

/// A local access that does not change the tree's tag does not change a tag below it in the
/// order either.
pub proof fn lemma_dmg_local_noop(r: WNode, s: WNode, wr: bool)
    requires dmg_le(r, s), w_local(s, wr) == Some(s),
    ensures w_local(r, wr) == Some(r),
{
}

/// The transitions keep Miri's invariants of a tag.
pub proof fn lemma_ok_local(n: WNode, wr: bool)
    requires wn_ok(n), w_local(n, wr) is Some,
    ensures wn_ok(w_local(n, wr)->Some_0),
{
}

pub proof fn lemma_ok_foreign(n: WNode, wr: bool)
    requires wn_ok(n), w_foreign(n, wr) is Some,
    ensures wn_ok(w_foreign(n, wr)->Some_0),
{
}

pub proof fn lemma_ok_unprotect(n: WNode)
    requires wn_ok(n),
    ensures wn_ok(w_unprotect(n)),
{
}

/// The summary of `t` is exact: what the protector end access is.
pub open spec fn summ_ok(s: Summ, n: WNode) -> bool {
    match s {
        Summ::Written => n.perm == Perm::Active,
        Summ::Read => n.initialized && n.perm != Perm::Active && n.perm != Perm::Disabled,
        Summ::Nothing => !n.initialized && n.perm != Perm::Active,
    }
}

pub proof fn lemma_summ_local(s: Summ, n: WNode, wr: bool)
    requires summ_ok(s, n), wn_ok(n), n.protected, w_local(n, wr) is Some,
    ensures summ_ok(summ_step(s, wr), w_local(n, wr)->Some_0),
{
}

pub proof fn lemma_summ_foreign(s: Summ, n: WNode, wr: bool)
    requires summ_ok(s, n), wn_ok(n), n.protected, w_foreign(n, wr) is Some,
    ensures summ_ok(s, w_foreign(n, wr)->Some_0),
{
}

/// The protector end access happens exactly when the summary is not `Nothing`, and is a write
/// exactly when it is `Written`.
pub proof fn lemma_summ_end(s: Summ, n: WNode)
    requires summ_ok(s, n), wn_ok(n), n.protected, !n.cell,
    ensures
        (!(s is Nothing)) == (n.protected && n.initialized && n.perm != Perm::Disabled && !n.cell),
        (s is Written) == (n.perm == Perm::Active),
{
}

/// A tag's state relative to a protected descendant (`anc_ok`): whatever reads or writes the
/// descendant saw at the location, its ancestors saw them too, as local accesses.
pub open spec fn anc_ok(p: WNode, x: WNode) -> bool {
    &&& p.initialized ==> x.initialized && x.perm != Perm::Disabled
    &&& p.perm == Perm::Active ==> x.perm == Perm::Active
}

/// How an access reaches a tag: local, foreign, not at all.
pub enum K {
    L,
    F,
    N,
}

pub open spec fn kstep(n: WNode, k: K, wr: bool) -> Option<WNode> {
    match k {
        K::L => w_local(n, wr),
        K::F => w_foreign(n, wr),
        K::N => Some(n),
    }
}

/// An access keeps `anc_ok` between a protected tag and its ancestor when it is local to the
/// ancestor whenever it is to the tag, and foreign to the tag whenever it is to the ancestor.
pub proof fn lemma_anc_ok_step(p: WNode, x: WNode, kp: K, kx: K, wr: bool)
    requires
        anc_ok(p, x), wn_ok(p), wn_ok(x), p.protected, !x.cell,
        kstep(p, kp, wr) is Some, kstep(x, kx, wr) is Some,
        kp is L ==> kx is L,
        kx is F ==> kp is F,
    ensures anc_ok(kstep(p, kp, wr)->Some_0, kstep(x, kx, wr)->Some_0),
{
}

/// A local access of the protector end kind of `p` does not change an ancestor of `p`.
pub proof fn lemma_end_local_noop(p: WNode, x: WNode)
    requires anc_ok(p, x), wn_ok(x), p.protected, p.initialized, p.perm != Perm::Disabled,
    ensures
        w_local(x, p.perm == Perm::Active) is Some,
        w_local(x, p.perm == Perm::Active)->Some_0 == x,
{
}

/// The same for `p` itself.
pub proof fn lemma_end_self_noop(p: WNode)
    requires wn_ok(p), p.initialized, p.perm != Perm::Disabled,
    ensures
        w_local(p, p.perm == Perm::Active) is Some,
        w_local(p, p.perm == Perm::Active)->Some_0 == p,
{
}


// =============================================================================================
// Part 5. Invariants of the tree semantics
// =============================================================================================

/// A `Cell` acts through its nearest ancestor that is not a `Cell`.
pub open spec fn cell_ok(a: AbsState, c: nat) -> bool {
    let al = a.nodes[c].alias;
    &&& al < a.count
    &&& !a.nodes[al].cell
    &&& a.nodes[c].ancestors.contains(al)
    &&& a.nodes[al].main == a.nodes[c].main
    &&& forall|u: nat| #[trigger] a.nodes[c].ancestors.contains(u) && !a.nodes[u].cell
        ==> a.nodes[al].ancestors.contains(u)
}

/// The invariants of the states the tree semantics reaches: each tag's ancestors form a chain of
/// older tags of its tree; `Cell`s act through their nearest non-`Cell` ancestor; Miri's
/// invariants of each tag; and `anc_ok` between a protected tag and each of its ancestors.
#[verifier::opaque]
pub open spec fn ti(a: AbsState) -> bool {
    &&& forall|x: nat| x < a.count ==> #[trigger] a.nodes.dom().contains(x)
    &&& forall|x: nat| x < a.count ==> {
        &&& a.nodes.dom().contains(x)
        &&& node_ok(#[trigger] a.nodes[x])
        &&& a.nodes[x].ancestors.contains(x)
        &&& (a.nodes[x].cell ==> cell_ok(a, x))
    }
    &&& forall|x: nat, u: nat| x < a.count && #[trigger] a.nodes[x].ancestors.contains(u)
        ==> u <= x && a.nodes[u].main == a.nodes[x].main
    &&& forall|x: nat, u: nat, v: nat|
        #![trigger a.nodes[x].ancestors.contains(u), a.nodes[u].ancestors.contains(v)]
        x < a.count && a.nodes[x].ancestors.contains(u) && a.nodes[u].ancestors.contains(v)
        ==> a.nodes[x].ancestors.contains(v)
    &&& forall|x: nat, u: nat, v: nat|
        #![trigger a.nodes[x].ancestors.contains(u), a.nodes[x].ancestors.contains(v)]
        x < a.count && a.nodes[x].ancestors.contains(u) && a.nodes[x].ancestors.contains(v)
        && u <= v ==> a.nodes[v].ancestors.contains(u)
    &&& forall|p: nat, x: nat| #![trigger a.nodes[p].ancestors.contains(x), a.nodes[x]]
        p < a.count && a.nodes[p].ancestors.contains(x) && x != p && a.nodes[p].protected
        && !a.nodes[x].cell ==> anc_ok(of_node(a.nodes[p]), of_node(a.nodes[x]))
}

pub proof fn lemma_ti_init()
    ensures ti(tree_init()),
{
    reveal(ti);
    let a = tree_init();
    assert(a.nodes[0] == root_node());
    assert forall|x: nat, u: nat| x < a.count && #[trigger] a.nodes[x].ancestors.contains(u)
        implies u <= x && a.nodes[u].main == a.nodes[x].main by {
        assert(x == 0);
        assert(u == 0);
    }
}

/// How the access with local tags `l` and foreign tags `f` reaches tag `t`.
pub open spec fn kof(l: ISet<nat>, f: ISet<nat>, t: nat) -> K {
    if l.contains(t) { K::L } else if f.contains(t) { K::F } else { K::N }
}

/// Two nodes with the same place in the tree.
pub open spec fn same_shape(m: Node, n: Node) -> bool {
    &&& m.ancestors == n.ancestors
    &&& m.main == n.main
    &&& m.alias == n.alias
    &&& m.cell == n.cell
}

/// Two nodes with the same place in the tree and the same flags.
pub open spec fn same_place(m: Node, n: Node) -> bool {
    &&& same_shape(m, n)
    &&& m.exposed == n.exposed
    &&& m.stored == n.stored
    &&& m.protected == n.protected
    &&& m.strong == n.strong
}

pub proof fn lemma_apply_step(a: AbsState, l: ISet<nat>, f: ISet<nat>, t: nat, wr: bool)
    ensures
        (apply_step(a, l, f, t, wr) is Some) == (kstep(of_node(a.nodes[t]), kof(l, f, t), wr)
            is Some),
        apply_step(a, l, f, t, wr) is Some ==> {
            &&& of_node(apply_step(a, l, f, t, wr)->Some_0) == kstep(of_node(a.nodes[t]),
                kof(l, f, t), wr)->Some_0
            &&& same_place(apply_step(a, l, f, t, wr)->Some_0, a.nodes[t])
        },
{
    lemma_of_local(a.nodes[t], wr);
    lemma_of_foreign(a.nodes[t], wr);
}

/// The state after a successful access: every tag's transition, nothing else changes.
pub proof fn lemma_tapply(a: AbsState, l: ISet<nat>, f: ISet<nat>, wr: bool)
    ensures
        (tapply(a, l, f, wr) is Some) == (forall|t: nat| t < a.count
            ==> #[trigger] apply_step(a, l, f, t, wr) is Some),
        tapply(a, l, f, wr) is Some ==> {
            let b = tapply(a, l, f, wr)->Some_0;
            &&& b.count == a.count
            &&& b.unknown_exposed == a.unknown_exposed
            &&& forall|t: nat| t < a.count ==> #[trigger] b.nodes.dom().contains(t)
            &&& forall|t: nat| t < a.count ==> {
                &&& b.nodes.dom().contains(t)
                &&& #[trigger] b.nodes[t] == apply_step(a, l, f, t, wr)->Some_0
                &&& same_place(b.nodes[t], a.nodes[t])
                &&& of_node(b.nodes[t]) == kstep(of_node(a.nodes[t]), kof(l, f, t), wr)->Some_0
            }
        },
{
    reveal(tapply);
    if tapply(a, l, f, wr) is Some {
        let b = tapply(a, l, f, wr)->Some_0;
        assert forall|t: nat| t < a.count implies {
            &&& b.nodes.dom().contains(t)
            &&& #[trigger] b.nodes[t] == apply_step(a, l, f, t, wr)->Some_0
            &&& same_place(b.nodes[t], a.nodes[t])
            &&& of_node(b.nodes[t]) == kstep(of_node(a.nodes[t]), kof(l, f, t), wr)->Some_0
        } by {
            assert(apply_step(a, l, f, t, wr) is Some);
            lemma_apply_step(a, l, f, t, wr);
        }
    }
}

/// The places and flags of the tags are those of `a`, and Miri's per-tag invariants hold: the
/// invariants that do not depend on the permissions carry over.
pub open spec fn same_tree(a: AbsState, b: AbsState) -> bool {
    &&& b.count == a.count
    &&& forall|t: nat| t < a.count ==> #[trigger] b.nodes.dom().contains(t)
    &&& forall|t: nat| t < a.count ==> same_shape(#[trigger] b.nodes[t], a.nodes[t])
}

pub proof fn lemma_same_tree_ti(a: AbsState, b: AbsState)
    requires
        ti(a), same_tree(a, b),
        forall|t: nat| t < b.count ==> node_ok(#[trigger] b.nodes[t]),
        forall|p: nat, x: nat| #![trigger b.nodes[p].ancestors.contains(x), b.nodes[x]]
            p < b.count && b.nodes[p].ancestors.contains(x) && x != p && b.nodes[p].protected
            && !b.nodes[x].cell ==> anc_ok(of_node(b.nodes[p]), of_node(b.nodes[x])),
    ensures ti(b),
{
    reveal(ti);
    assert forall|x: nat| x < b.count implies {
        &&& b.nodes.dom().contains(x)
        &&& node_ok(#[trigger] b.nodes[x])
        &&& b.nodes[x].ancestors.contains(x)
        &&& (b.nodes[x].cell ==> cell_ok(b, x))
    } by {
        assert(same_shape(b.nodes[x], a.nodes[x]));
        assert(a.nodes[x].ancestors.contains(x));
        if b.nodes[x].cell {
            assert(cell_ok(a, x));
            let al = a.nodes[x].alias;
            assert(same_shape(b.nodes[al], a.nodes[al]));
            assert forall|u: nat| #[trigger] b.nodes[x].ancestors.contains(u) && !b.nodes[u].cell
                implies b.nodes[al].ancestors.contains(u) by {
                assert(a.nodes[x].ancestors.contains(u));
                assert(u <= x);
                assert(same_shape(b.nodes[u], a.nodes[u]));
            }
        }
    }
    assert forall|x: nat, u: nat| x < b.count && #[trigger] b.nodes[x].ancestors.contains(u)
        implies u <= x && b.nodes[u].main == b.nodes[x].main by {
        assert(same_shape(b.nodes[x], a.nodes[x]));
        assert(a.nodes[x].ancestors.contains(u));
        assert(same_shape(b.nodes[u], a.nodes[u]));
    }
    assert forall|x: nat, u: nat, v: nat|
        #![trigger b.nodes[x].ancestors.contains(u), b.nodes[u].ancestors.contains(v)]
        x < b.count && b.nodes[x].ancestors.contains(u) && b.nodes[u].ancestors.contains(v)
        implies b.nodes[x].ancestors.contains(v) by {
        assert(same_shape(b.nodes[x], a.nodes[x]));
        assert(a.nodes[x].ancestors.contains(u));
        assert(u <= x);
        assert(same_shape(b.nodes[u], a.nodes[u]));
        assert(a.nodes[u].ancestors.contains(v));
    }
    assert forall|x: nat, u: nat, v: nat|
        #![trigger b.nodes[x].ancestors.contains(u), b.nodes[x].ancestors.contains(v)]
        x < b.count && b.nodes[x].ancestors.contains(u) && b.nodes[x].ancestors.contains(v)
        && u <= v implies b.nodes[v].ancestors.contains(u) by {
        assert(same_shape(b.nodes[x], a.nodes[x]));
        assert(a.nodes[x].ancestors.contains(u));
        assert(a.nodes[x].ancestors.contains(v));
        assert(v <= x);
        assert(same_shape(b.nodes[v], a.nodes[v]));
        assert(a.nodes[v].ancestors.contains(u));
    }
}

/// A successful access keeps the invariants when it is local to the ancestors of a protected
/// tag whenever it is to the tag, and foreign to the tag whenever it is to an ancestor.
pub proof fn lemma_tapply_ti(a: AbsState, l: ISet<nat>, f: ISet<nat>, wr: bool)
    requires
        ti(a),
        tapply(a, l, f, wr) is Some,
        forall|p: nat, x: nat| #![trigger a.nodes[p].ancestors.contains(x), l.contains(p)]
            #![trigger a.nodes[p].ancestors.contains(x), f.contains(x)]
            p < a.count && a.nodes[p].ancestors.contains(x) && x != p && a.nodes[p].protected
            && !a.nodes[x].cell ==> (l.contains(p) ==> l.contains(x)) && (f.contains(x)
            ==> l.contains(p) || f.contains(p)),
    ensures
        ti(tapply(a, l, f, wr)->Some_0),
        same_tree(a, tapply(a, l, f, wr)->Some_0),
{
    reveal(ti);
    lemma_tapply(a, l, f, wr);
    let b = tapply(a, l, f, wr)->Some_0;
    assert forall|t: nat| t < b.count implies node_ok(#[trigger] b.nodes[t]) by {
        assert(node_ok(a.nodes[t]));
        assert(apply_step(a, l, f, t, wr) is Some);
        lemma_apply_step(a, l, f, t, wr);
        let k = kof(l, f, t);
        if k is L { lemma_ok_local(of_node(a.nodes[t]), wr); }
        if k is F { lemma_ok_foreign(of_node(a.nodes[t]), wr); }
    }
    assert forall|p: nat, x: nat| #![trigger b.nodes[p].ancestors.contains(x), b.nodes[x]]
        p < b.count && b.nodes[p].ancestors.contains(x) && x != p && b.nodes[p].protected
        && !b.nodes[x].cell implies anc_ok(of_node(b.nodes[p]), of_node(b.nodes[x])) by {
        assert(same_place(b.nodes[p], a.nodes[p]));
        assert(a.nodes[p].ancestors.contains(x));
        assert(x <= p);
        assert(same_place(b.nodes[x], a.nodes[x]));
        assert(anc_ok(of_node(a.nodes[p]), of_node(a.nodes[x])));
        assert(node_ok(a.nodes[p]));
        assert(node_ok(a.nodes[x]));
        assert(apply_step(a, l, f, p, wr) is Some);
        assert(apply_step(a, l, f, x, wr) is Some);
        lemma_apply_step(a, l, f, p, wr);
        lemma_apply_step(a, l, f, x, wr);
        lemma_anc_ok_step(of_node(a.nodes[p]), of_node(a.nodes[x]), kof(l, f, p), kof(l, f, x), wr);
    }
    assert forall|t: nat| t < a.count implies same_shape(#[trigger] b.nodes[t], a.nodes[t]) by {
        assert(same_place(b.nodes[t], a.nodes[t]));
    }
    lemma_same_tree_ti(a, b);
}


/// The tags an access through `e` (of the allocation's tree) treats as local are the ancestors
/// of `e` (for a `Cell`, those of the tag it acts through: the same ones, `Cell`s aside).
pub proof fn lemma_main_sets(a: AbsState, e: nat, y: nat)
    requires ti(a), e < a.count, y < a.count,
    ensures ({
        let x = eff(a, e);
        &&& x < a.count
        &&& !a.nodes[x].cell
        &&& a.nodes[x].main == a.nodes[e].main
        &&& a.nodes[e].ancestors.contains(x)
        &&& local_set(a, x).contains(y) == (!a.nodes[y].cell && a.nodes[e].ancestors.contains(y))
        &&& foreign_set(a, x).contains(y) == (!a.nodes[y].cell && !a.nodes[e].ancestors.contains(y))
    }),
{
    reveal(ti);
    assert(node_ok(a.nodes[e]));
    assert(a.nodes[e].ancestors.contains(e));
    if a.nodes[e].cell {
        assert(cell_ok(a, e));
        let al = a.nodes[e].alias;
        if a.nodes[al].ancestors.contains(y) {
            assert(a.nodes[e].ancestors.contains(al));
        }
        if !a.nodes[y].cell && a.nodes[e].ancestors.contains(y) {
            assert(a.nodes[al].ancestors.contains(y));
        }
    }
}

/// The sets of an access through `e`, of the allocation's tree, meet `lemma_tapply_ti`'s
/// condition.
pub proof fn lemma_main_closure(a: AbsState, e: nat)
    requires ti(a), e < a.count,
    ensures ({
        let l = local_set(a, eff(a, e));
        let f = foreign_set(a, eff(a, e));
        forall|p: nat, x: nat| #![trigger a.nodes[p].ancestors.contains(x), l.contains(p)]
            #![trigger a.nodes[p].ancestors.contains(x), f.contains(x)]
            p < a.count && a.nodes[p].ancestors.contains(x) && x != p && a.nodes[p].protected
            && !a.nodes[x].cell ==> (l.contains(p) ==> l.contains(x)) && (f.contains(x)
            ==> l.contains(p) || f.contains(p))
    }),
{
    reveal(ti);
    let l = local_set(a, eff(a, e));
    let f = foreign_set(a, eff(a, e));
    assert forall|p: nat, x: nat| #![trigger a.nodes[p].ancestors.contains(x), l.contains(p)]
        #![trigger a.nodes[p].ancestors.contains(x), f.contains(x)]
        p < a.count && a.nodes[p].ancestors.contains(x) && x != p && a.nodes[p].protected
        && !a.nodes[x].cell implies (l.contains(p) ==> l.contains(x)) && (f.contains(x)
        ==> l.contains(p) || f.contains(p)) by {
        lemma_main_sets(a, e, p);
        assert(x <= p);
        lemma_main_sets(a, e, x);
        assert(node_ok(a.nodes[p]));
        if l.contains(p) {
            assert(a.nodes[e].ancestors.contains(p));
        }
    }
}

/// Ending a protector (dropping it from a tag) keeps the invariants.
pub proof fn lemma_unprotect_ti(b: AbsState, p: nat)
    requires ti(b), p < b.count,
    ensures
        ti(set_node(b, p, unprotect(b.nodes[p]))),
        same_tree(b, set_node(b, p, unprotect(b.nodes[p]))),
        set_node(b, p, unprotect(b.nodes[p])).unknown_exposed == b.unknown_exposed,
{
    reveal(ti);
    let c = set_node(b, p, unprotect(b.nodes[p]));
    assert forall|t: nat| t < b.count implies #[trigger] c.nodes.dom().contains(t) by {
        assert(b.nodes.dom().contains(t));
    }
    assert forall|t: nat| t < b.count implies same_shape(#[trigger] c.nodes[t], b.nodes[t]) by {
        assert(b.nodes.dom().contains(t));
    }
    assert forall|t: nat| t < c.count implies node_ok(#[trigger] c.nodes[t]) by {
        assert(b.nodes.dom().contains(t));
        assert(node_ok(b.nodes[t]));
        if t == p {
            lemma_of_unprotect(b.nodes[p]);
            lemma_ok_unprotect(of_node(b.nodes[p]));
        }
    }
    assert forall|q: nat, x: nat| #![trigger c.nodes[q].ancestors.contains(x), c.nodes[x]]
        q < c.count && c.nodes[q].ancestors.contains(x) && x != q && c.nodes[q].protected
        && !c.nodes[x].cell implies anc_ok(of_node(c.nodes[q]), of_node(c.nodes[x])) by {
        assert(b.nodes.dom().contains(q));
        assert(q != p);
        assert(b.nodes[q].ancestors.contains(x));
        assert(x <= q);
        assert(b.nodes.dom().contains(x));
        assert(anc_ok(of_node(b.nodes[q]), of_node(b.nodes[x])));
    }
    lemma_same_tree_ti(b, c);
}

/// Exposing keeps the invariants.
pub proof fn lemma_expose_ti(a: AbsState, e: nat)
    requires ti(a), e < a.count,
    ensures ({
        let c = set_node(a, e, Node { exposed: true, ..a.nodes[e] });
        &&& ti(c)
        &&& same_tree(a, c)
        &&& forall|t: nat| t < a.count ==> of_node(#[trigger] c.nodes[t]) == of_node(a.nodes[t])
    }),
{
    reveal(ti);
    let x = e;
    let c = set_node(a, x, Node { exposed: true, ..a.nodes[x] });
    assert forall|t: nat| t < a.count implies #[trigger] c.nodes.dom().contains(t) by {
        assert(a.nodes.dom().contains(t));
    }
    assert forall|t: nat| t < a.count implies same_shape(#[trigger] c.nodes[t], a.nodes[t])
        && of_node(c.nodes[t]) == of_node(a.nodes[t]) by {
        assert(a.nodes.dom().contains(t));
    }
    assert forall|t: nat| t < c.count implies node_ok(#[trigger] c.nodes[t]) by {
        assert(node_ok(a.nodes[t]));
        assert(of_node(c.nodes[t]) == of_node(a.nodes[t]));
    }
    assert forall|q: nat, y: nat| #![trigger c.nodes[q].ancestors.contains(y), c.nodes[y]]
        q < c.count && c.nodes[q].ancestors.contains(y) && y != q && c.nodes[q].protected
        && !c.nodes[y].cell implies anc_ok(of_node(c.nodes[q]), of_node(c.nodes[y])) by {
        assert(same_shape(c.nodes[q], a.nodes[q]));
        assert(of_node(c.nodes[q]) == of_node(a.nodes[q]));
        assert(a.nodes[q].ancestors.contains(y));
        assert(y <= q);
        assert(of_node(c.nodes[y]) == of_node(a.nodes[y]));
        assert(same_shape(c.nodes[y], a.nodes[y]));
        assert(anc_ok(of_node(a.nodes[q]), of_node(a.nodes[y])));
    }
    lemma_same_tree_ti(a, c);
}

/// A new tag keeps the invariants, if its retag read its parent (the instrumentation's order)
/// when it is protected and initialized: then its ancestors are initialized too.
pub proof fn lemma_add_node_ti(b: AbsState, q: Option<nat>, g: Retag)
    requires
        ti(b),
        q is Some ==> q->Some_0 < b.count,
        q is None ==> !new_is_cell(g),
        q is Some && g.is_protected && g.covers && !new_is_cell(g) ==> forall|x: nat|
            #[trigger] b.nodes[q->Some_0].ancestors.contains(x) && !b.nodes[x].cell
            ==> b.nodes[x].initialized && b.nodes[x].perm != Perm::Disabled,
    ensures ({
        let c = add_node(b, new_node(b, q, b.count, g));
        &&& ti(c)
        &&& c.count == b.count + 1
        &&& c.unknown_exposed == b.unknown_exposed
        &&& c.nodes[b.count] == new_node(b, q, b.count, g)
        &&& forall|t: nat| t < b.count ==> #[trigger] c.nodes[t] == b.nodes[t]
    }),
{
    reveal(ti);
    let n = b.count;
    let nd = new_node(b, q, n, g);
    let c = add_node(b, nd);
    assert forall|t: nat| t < b.count implies #[trigger] c.nodes[t] == b.nodes[t] by {
        assert(b.nodes.dom().contains(t));
    }
    assert(c.nodes[n] == nd);
    // The new node's ancestors: its own, and its parent's.
    assert forall|u: nat| #[trigger] nd.ancestors.contains(u) implies u == n || (q is Some
        && b.nodes[q->Some_0].ancestors.contains(u)) by {}
    if q is Some {
        let pq = q->Some_0;
        assert(node_ok(b.nodes[pq]));
        assert(b.nodes[pq].ancestors.contains(pq));
        if b.nodes[pq].cell {
            assert(cell_ok(b, pq));
        }
    }
    assert forall|x: nat| x < c.count implies {
        &&& c.nodes.dom().contains(x)
        &&& node_ok(#[trigger] c.nodes[x])
        &&& c.nodes[x].ancestors.contains(x)
        &&& (c.nodes[x].cell ==> cell_ok(c, x))
    } by {
        if x < n {
            assert(b.nodes.dom().contains(x));
            assert(node_ok(b.nodes[x]));
            if c.nodes[x].cell {
                assert(cell_ok(b, x));
                let al = b.nodes[x].alias;
                assert(c.nodes[al] == b.nodes[al]);
                assert forall|u: nat| #[trigger] c.nodes[x].ancestors.contains(u) && !c.nodes[u].cell
                    implies c.nodes[al].ancestors.contains(u) by {
                    assert(u <= x);
                    assert(c.nodes[u] == b.nodes[u]);
                }
            }
        } else {
            assert(x == n);
            if nd.cell {
                let pq = q->Some_0;
                let al = nd.alias;
                assert(al == eff(b, pq));
                assert forall|u: nat| #[trigger] c.nodes[x].ancestors.contains(u) && !c.nodes[u].cell
                    implies c.nodes[al].ancestors.contains(u) by {
                    assert(u != n);
                    assert(b.nodes[pq].ancestors.contains(u));
                    assert(u <= pq);
                    assert(c.nodes[u] == b.nodes[u]);
                    if b.nodes[pq].cell {
                        assert(cell_ok(b, pq));
                    }
                }
            }
        }
    }
    assert forall|x: nat, u: nat| x < c.count && #[trigger] c.nodes[x].ancestors.contains(u)
        implies u <= x && c.nodes[u].main == c.nodes[x].main by {
        if x < n {
            assert(b.nodes[x].ancestors.contains(u));
            assert(u <= x);
            assert(c.nodes[u] == b.nodes[u]);
        } else if u != n {
            assert(b.nodes[q->Some_0].ancestors.contains(u));
            assert(u <= q->Some_0);
            assert(c.nodes[u] == b.nodes[u]);
        }
    }
    assert forall|x: nat, u: nat, v: nat|
        #![trigger c.nodes[x].ancestors.contains(u), c.nodes[u].ancestors.contains(v)]
        x < c.count && c.nodes[x].ancestors.contains(u) && c.nodes[u].ancestors.contains(v)
        implies c.nodes[x].ancestors.contains(v) by {
        if x < n {
            assert(b.nodes[x].ancestors.contains(u));
            assert(u <= x);
            assert(c.nodes[u] == b.nodes[u]);
        } else if u != n {
            let pq = q->Some_0;
            assert(b.nodes[pq].ancestors.contains(u));
            assert(u <= pq);
            assert(c.nodes[u] == b.nodes[u]);
            assert(b.nodes[pq].ancestors.contains(v));
        }
    }
    assert forall|x: nat, u: nat, v: nat|
        #![trigger c.nodes[x].ancestors.contains(u), c.nodes[x].ancestors.contains(v)]
        x < c.count && c.nodes[x].ancestors.contains(u) && c.nodes[x].ancestors.contains(v)
        && u <= v implies c.nodes[v].ancestors.contains(u) by {
        if x < n {
            assert(b.nodes[x].ancestors.contains(u));
            assert(b.nodes[x].ancestors.contains(v));
            assert(v <= x);
            assert(c.nodes[v] == b.nodes[v]);
        } else if v != n {
            let pq = q->Some_0;
            assert(u != n);
            assert(b.nodes[pq].ancestors.contains(u));
            assert(b.nodes[pq].ancestors.contains(v));
            assert(v <= pq);
            assert(c.nodes[v] == b.nodes[v]);
        } else {
            assert(c.nodes[n].ancestors.contains(u));
        }
    }
    assert forall|p: nat, x: nat| #![trigger c.nodes[p].ancestors.contains(x), c.nodes[x]]
        p < c.count && c.nodes[p].ancestors.contains(x) && x != p && c.nodes[p].protected
        && !c.nodes[x].cell implies anc_ok(of_node(c.nodes[p]), of_node(c.nodes[x])) by {
        if p < n {
            assert(b.nodes[p].ancestors.contains(x));
            assert(x <= p);
            assert(c.nodes[x] == b.nodes[x]);
            assert(anc_ok(of_node(b.nodes[p]), of_node(b.nodes[x])));
        } else {
            let pq = q->Some_0;
            assert(b.nodes[pq].ancestors.contains(x));
            assert(x <= pq);
            assert(c.nodes[x] == b.nodes[x]);
        }
    }
}


// =============================================================================================
// Part 6. Simulation: every watched monitor follows the tree
// =============================================================================================

/// The bits of the pointers of tag `x` are what they say.
pub open spec fn bits_ok(a: AbsState, d: WDrv, x: nat) -> bool {
    let b = d.bits[x as int];
    &&& b.wild == !a.nodes[x].main
    &&& b.w == (d.wtag is Some && a.nodes[x].ancestors.contains(d.wtag->Some_0))
    &&& b.t == (d.ttag is Some && a.nodes[x].ancestors.contains(d.ttag->Some_0))
}

/// The watched monitor's state against the tree's: the bits are exact; `w` is at most as
/// restricted as the tree's tag (`dmg_le`: the monitor skips the protector end accesses of the
/// tags it does not watch); the summary of `t` is exact; `w_under_t` is exact; nothing is
/// exposed unless the monitor knows it.
#[verifier::opaque]
pub open spec fn rel(a: AbsState, d: WDrv) -> bool {
    &&& d.bits.len() == a.count
    &&& forall|x: nat| x < a.count ==> #[trigger] bits_ok(a, d, x)
    &&& (d.m.w is Some) == (d.wtag is Some)
    &&& d.wtag is Some ==> {
        let y = d.wtag->Some_0;
        &&& y < a.count
        &&& dmg_le(d.m.w->Some_0, of_node(a.nodes[y]))
        &&& d.m.w_main == a.nodes[y].main
    }
    &&& (d.m.t is NotYet) == (d.ttag is None)
    &&& d.ttag is Some ==> {
        let z = d.ttag->Some_0;
        &&& z < a.count
        &&& (d.m.t is Open) == a.nodes[z].protected
        &&& d.m.t is Open ==> d.m.t->Open_1 == a.nodes[z].main && summ_ok(d.m.t->Open_0,
            of_node(a.nodes[z]))
    }
    &&& d.m.w_under_t == (d.wtag is Some && d.ttag is Some && d.wtag != d.ttag
        && a.nodes[d.wtag->Some_0].ancestors.contains(d.ttag->Some_0))
    &&& !d.m.exposed ==> !a.unknown_exposed && forall|x: nat| x < a.count
        ==> !(#[trigger] a.nodes[x]).exposed
}

/// The watched step on `w` is the tree's step on the tag `w` for an access through `e`.
pub proof fn lemma_w_main(a: AbsState, d: WDrv, e: nat, y: nat, wr: bool)
    requires ti(a), rel(a, d), e < a.count, d.wtag == Some(y),
    ensures
        w_step(of_node(a.nodes[y]), d.bits[e as int].w, wr) == kstep(of_node(a.nodes[y]),
            kof(local_set(a, eff(a, e)), foreign_set(a, eff(a, e)), y), wr),
{
    reveal(rel);
    assert(bits_ok(a, d, e));
    lemma_main_sets(a, e, y);
}

pub proof fn lemma_t_main(a: AbsState, d: WDrv, e: nat, z: nat, wr: bool)
    requires ti(a), rel(a, d), e < a.count, d.ttag == Some(z), a.nodes[z].protected,
    ensures
        kof(local_set(a, eff(a, e)), foreign_set(a, eff(a, e)), z) == (if d.bits[e as int].t {
            K::L } else { K::F }),
{
    reveal(rel);
    reveal(ti);
    assert(bits_ok(a, d, e));
    lemma_main_sets(a, e, z);
    assert(node_ok(a.nodes[z]));
}

/// After an access that changed the permissions only, the relation holds again if it holds
/// for `w` and `t`.
pub proof fn lemma_rel_perms(a: AbsState, b: AbsState, d: WDrv, d2: WDrv)
    requires
        rel(a, d),
        b.count == a.count,
        b.unknown_exposed == a.unknown_exposed,
        forall|t: nat| t < a.count ==> same_place(#[trigger] b.nodes[t], a.nodes[t]),
        d2.bits == d.bits, d2.wtag == d.wtag, d2.ttag == d.ttag,
        d2.m.w_main == d.m.w_main, d2.m.w_under_t == d.m.w_under_t, d2.m.exposed == d.m.exposed,
        (d2.m.w is Some) == (d.m.w is Some),
        (d2.m.t is NotYet) == (d.m.t is NotYet),
        d.wtag is Some ==> dmg_le(d2.m.w->Some_0, of_node(b.nodes[d.wtag->Some_0])),
        d.ttag is Some ==> {
            let z = d.ttag->Some_0;
            &&& (d2.m.t is Open) == (d.m.t is Open)
            &&& d2.m.t is Open ==> d2.m.t->Open_1 == d.m.t->Open_1 && summ_ok(d2.m.t->Open_0,
                of_node(b.nodes[z]))
        },
    ensures rel(b, d2),
{
    reveal(rel);
    assert forall|x: nat| x < b.count implies #[trigger] bits_ok(b, d2, x) by {
        assert(bits_ok(a, d, x));
        assert(same_place(b.nodes[x], a.nodes[x]));
    }
    if d.wtag is Some {
        assert(same_place(b.nodes[d.wtag->Some_0], a.nodes[d.wtag->Some_0]));
    }
    if d.ttag is Some {
        assert(same_place(b.nodes[d.ttag->Some_0], a.nodes[d.ttag->Some_0]));
    }
    if !d.m.exposed {
        assert forall|x: nat| x < b.count implies !(#[trigger] b.nodes[x]).exposed by {
            assert(same_place(b.nodes[x], a.nodes[x]));
        }
    }
}

/// An access through a tag of the allocation's tree.
pub proof fn lemma_sim_main(a: AbsState, d: WDrv, e: nat, wr: bool)
    requires ti(a), rel(a, d), e < a.count, a.nodes[e].main,
    ensures ({
        let l = local_set(a, eff(a, e));
        let f = foreign_set(a, eff(a, e));
        let o = tapply(a, l, f, wr);
        let wo = wm_access(d.m, WPtr::Bits(d.bits[e as int]), wr);
        &&& !(wo is Unsup)
        &&& wo is Ub ==> o is None
        &&& o is Some ==> wo is Ok && rel(o->Some_0, WDrv { m: wo->Ok_0, ..d }) && ti(o->Some_0)
    }),
{
    reveal(rel);
    reveal(ti);
    let l = local_set(a, eff(a, e));
    let f = foreign_set(a, eff(a, e));
    let o = tapply(a, l, f, wr);
    let wo = wm_access(d.m, WPtr::Bits(d.bits[e as int]), wr);
    assert(bits_ok(a, d, e));
    lemma_tapply(a, l, f, wr);
    if d.wtag is Some {
        let y = d.wtag->Some_0;
        lemma_w_main(a, d, e, y, wr);
        lemma_apply_step(a, l, f, y, wr);
        if w_step(of_node(a.nodes[y]), d.bits[e as int].w, wr) is Some {
            lemma_dmg_step(d.m.w->Some_0, of_node(a.nodes[y]), d.bits[e as int].w, wr);
        } else {
            assert(apply_step(a, l, f, y, wr) is None);
            if w_step(d.m.w->Some_0, d.bits[e as int].w, wr) is Some {
            }
        }
        if wo is Ub {
            if w_step(of_node(a.nodes[y]), d.bits[e as int].w, wr) is Some {
                lemma_dmg_step(d.m.w->Some_0, of_node(a.nodes[y]), d.bits[e as int].w, wr);
            }
            assert(apply_step(a, l, f, y, wr) is None);
        }
    }
    if o is Some {
        let b = o->Some_0;
        lemma_main_closure(a, e);
        lemma_tapply_ti(a, l, f, wr);
        let m2 = wo->Ok_0;
        let d2 = WDrv { m: m2, ..d };
        if d.wtag is Some {
            let y = d.wtag->Some_0;
            assert(apply_step(a, l, f, y, wr) is Some);
            lemma_dmg_step(d.m.w->Some_0, of_node(a.nodes[y]), d.bits[e as int].w, wr);
            assert(of_node(b.nodes[y]) == kstep(of_node(a.nodes[y]), kof(l, f, y), wr)->Some_0);
        }
        if d.ttag is Some && d.m.t is Open {
            let z = d.ttag->Some_0;
            assert(node_ok(a.nodes[z]));
            lemma_t_main(a, d, e, z, wr);
            assert(apply_step(a, l, f, z, wr) is Some);
            assert(of_node(b.nodes[z]) == kstep(of_node(a.nodes[z]), kof(l, f, z), wr)->Some_0);
            if d.bits[e as int].t {
                lemma_summ_local(d.m.t->Open_0, of_node(a.nodes[z]), wr);
            } else {
                lemma_summ_foreign(d.m.t->Open_0, of_node(a.nodes[z]), wr);
            }
        }
        assert forall|t: nat| t < a.count implies same_place(#[trigger] b.nodes[t], a.nodes[t]) by {
            assert(apply_step(a, l, f, t, wr) is Some);
        }
        lemma_rel_perms(a, b, d, d2);
    }
}


/// With nothing exposed, a wildcard access has no candidate: undefined behavior.
pub proof fn lemma_no_exposed_ub(a: AbsState, src: Option<nat>, wr: bool)
    requires !a.unknown_exposed, forall|x: nat| x < a.count ==> !(#[trigger] a.nodes[x]).exposed,
    ensures tree_wild(a, src, wr) is Ub,
{
    reveal(tree_wild);
    assert forall|own: ISet<nat>, c: nat| !#[trigger] wmain_cand(a, own, c, wr) by {
        if c < a.count {
            assert(!a.nodes[c].exposed);
        }
    }
}

pub proof fn lemma_tree_wild_unsup(a: AbsState, src: Option<nat>, wr: bool)
    ensures a.unknown_exposed ==> tree_wild(a, src, wr) is Unsup,
{
    reveal(tree_wild);
}

pub proof fn lemma_rel_basic(a: AbsState, d: WDrv)
    requires rel(a, d),
    ensures
        d.bits.len() == a.count,
        (d.m.w is Some) == (d.wtag is Some),
        (d.m.t is NotYet) == (d.ttag is None),
        d.wtag is Some ==> d.wtag->Some_0 < a.count,
        d.ttag is Some ==> d.ttag->Some_0 < a.count,
        forall|x: nat| x < a.count ==> #[trigger] bits_ok(a, d, x),
        !d.m.exposed ==> !a.unknown_exposed && forall|x: nat| x < a.count
            ==> !(#[trigger] a.nodes[x]).exposed,
{
    reveal(rel);
}

/// The step facts every event lemma gives: the watched monitor rejects only what the tree
/// rejects; when nothing is exposed, it fails as unsupported only where the tree does, and
/// decides whatever the tree decides; and the relation is kept.
pub open spec fn sim_ok(a: AbsState, d: WDrv, o: Out, wo: DOut) -> bool {
    &&& wo is Ub ==> o is Ub
    &&& wo is Unsup && !d.m.exposed ==> o is Unsup
    &&& o is Ok && !d.m.exposed ==> wo is Ok
    &&& o is Ok && wo is Ok ==> rel(o->Ok_0, wo->Ok_0) && ti(o->Ok_0)
}

pub proof fn lemma_sim_access(a: AbsState, d: WDrv, p: TPtr, wr: bool)
    requires ti(a), rel(a, d),
    ensures
        sim_ok(a, d, tree_access(a, p, wr), lift(wm_access(d.m, wptr(d, p), wr), d)),
        tree_access(a, p, wr) is Unsup ==> wm_access(d.m, wptr(d, p), wr) is Unsup,
        (lift(wm_access(d.m, wptr(d, p), wr), d) is Ok) ==> p is Tag && p->Tag_0 < a.count
            && a.nodes[p->Tag_0].main,
{
    lemma_rel_basic(a, d);
    match p {
        TPtr::Unknown => {},
        TPtr::Int => {
            lemma_tree_wild_unsup(a, None, wr);
            if !d.m.exposed {
                lemma_no_exposed_ub(a, None, wr);
            }
        },
        TPtr::Tag(e) => {
            if e < a.count {
                assert(bits_ok(a, d, e));
                lemma_main_sets(a, e, e);
                if a.nodes[e].main {
                    lemma_sim_main(a, d, e, wr);
                } else {
                    lemma_tree_wild_unsup(a, Some(eff(a, e)), wr);
                    if !d.m.exposed {
                        lemma_no_exposed_ub(a, Some(eff(a, e)), wr);
                    }
                }
            }
        },
    }
}

/// After the read access of a retag through `e`, the ancestors of `e` are initialized.
pub proof fn lemma_read_inits(a: AbsState, e: nat)
    requires
        ti(a), e < a.count, a.nodes[e].main,
        tapply(a, local_set(a, eff(a, e)), foreign_set(a, eff(a, e)), false) is Some,
    ensures ({
        let b = tapply(a, local_set(a, eff(a, e)), foreign_set(a, eff(a, e)), false)->Some_0;
        forall|x: nat| #[trigger] b.nodes[e].ancestors.contains(x) && !b.nodes[x].cell
            ==> b.nodes[x].initialized && b.nodes[x].perm != Perm::Disabled
    }),
{
    reveal(ti);
    let l = local_set(a, eff(a, e));
    let f = foreign_set(a, eff(a, e));
    let b = tapply(a, l, f, false)->Some_0;
    lemma_tapply(a, l, f, false);
    assert forall|x: nat| #[trigger] b.nodes[e].ancestors.contains(x) && !b.nodes[x].cell
        implies b.nodes[x].initialized && b.nodes[x].perm != Perm::Disabled by {
        assert(same_place(b.nodes[e], a.nodes[e]));
        assert(a.nodes[e].ancestors.contains(x));
        assert(x <= e);
        assert(same_place(b.nodes[x], a.nodes[x]));
        lemma_main_sets(a, e, x);
        assert(apply_step(a, l, f, x, false) is Some);
        lemma_apply_step(a, l, f, x, false);
    }
}

/// The relation after a new tag.
pub proof fn lemma_rel_add(b: AbsState, d: WDrv, q: Option<nat>, pb: WBits, g: Retag, pick_w: bool,
    pick_t: bool)
    requires
        ti(b), rel(b, d),
        q is Some ==> q->Some_0 < b.count && pb == d.bits[q->Some_0 as int],
        q is None ==> pb == (WBits { w: false, t: false, wild: true }) && !new_is_cell(g),
    ensures ({
        let n = b.count;
        let c = add_node(b, new_node(b, q, n, g));
        let (m2, nb) = wm_pick(d.m, pb, g, pick_w, pick_t);
        let d2 = WDrv {
            m: m2,
            bits: d.bits.push(nb),
            wtag: if d.m.w is None && m2.w is Some { Some(n) } else { d.wtag },
            ttag: if d.m.t is NotYet && !(m2.t is NotYet) { Some(n) } else { d.ttag },
        };
        rel(c, d2)
    }),
{
    reveal(rel);
    reveal(ti);
    let n = b.count;
    let nd = new_node(b, q, n, g);
    let c = add_node(b, nd);
    let (m2, nb) = wm_pick(d.m, pb, g, pick_w, pick_t);
    let d2 = WDrv {
        m: m2,
        bits: d.bits.push(nb),
        wtag: if d.m.w is None && m2.w is Some { Some(n) } else { d.wtag },
        ttag: if d.m.t is NotYet && !(m2.t is NotYet) { Some(n) } else { d.ttag },
    };
    assert forall|t: nat| t < b.count implies #[trigger] c.nodes[t] == b.nodes[t] by {
        assert(b.nodes.dom().contains(t));
    }
    assert(c.nodes[n] == nd);
    if q is Some {
        assert(bits_ok(b, d, q->Some_0));
    }
    assert forall|x: nat| x < c.count implies #[trigger] bits_ok(c, d2, x) by {
        if x < n {
            assert(bits_ok(b, d, x));
            assert(d2.bits[x as int] == d.bits[x as int]);
            if d.m.w is None && m2.w is Some {
                assert(!b.nodes[x].ancestors.contains(n)) by {
                    if b.nodes[x].ancestors.contains(n) { assert(n <= x); }
                }
            }
            if d.m.t is NotYet && !(m2.t is NotYet) {
                assert(!b.nodes[x].ancestors.contains(n)) by {
                    if b.nodes[x].ancestors.contains(n) { assert(n <= x); }
                }
            }
        } else {
            assert(x == n);
            assert(d2.bits[x as int] == nb);
        }
    }
    if d2.wtag is Some {
        let y = d2.wtag->Some_0;
        if y == n {
            assert(of_node(nd) == new_wnode(g));
        }
    }
    if d2.ttag is Some {
        let z = d2.ttag->Some_0;
        if z == n {
            assert(of_node(nd) == new_wnode(g));
        }
    }
    if d2.wtag is Some && d2.ttag is Some && d2.wtag != d2.ttag {
        let y = d2.wtag->Some_0;
        let z = d2.ttag->Some_0;
        if y != n && z == n {
            assert(!b.nodes[y].ancestors.contains(n)) by {
                if b.nodes[y].ancestors.contains(n) { assert(n <= y); }
            }
        }
    }
    if !d2.m.exposed {
        assert forall|x: nat| x < c.count implies !(#[trigger] c.nodes[x]).exposed by {
            if x < n { assert(c.nodes[x] == b.nodes[x]); }
        }
    }
}

pub proof fn lemma_sim_retag(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, a: AbsState,
    d: WDrv, parent: TPtr, g: Retag)
    requires ti(a), rel(a, d),
    ensures
        sim_ok(a, d, tree_retag(a, parent, g), drv_retag(pw, pt, d, parent, g)),
        tree_retag(a, parent, g) is Unsup ==> drv_retag(pw, pt, d, parent, g) is Unsup,
{
    lemma_rel_basic(a, d);
    let n = d.bits.len();
    let reads = g.covers && !new_is_cell(g);
    let r = if reads { tree_access(a, parent, false) } else { Out::Ok(a) };
    let wr0 = if reads { wm_access(d.m, wptr(d, parent), false) } else { WOut::Ok(d.m) };
    if reads {
        lemma_sim_access(a, d, parent, false);
    }
    if r is Ok && wr0 is Ok {
        let b = r->Ok_0;
        let m1 = wr0->Ok_0;
        let d1 = WDrv { m: m1, ..d };
        assert(rel(b, d1) && ti(b));
        lemma_rel_basic(b, d1);
        assert(wptr(d1, parent) == wptr(d, parent));
        assert((m1.w is None) == (d.m.w is None));
        assert((m1.t is NotYet) == (d.m.t is NotYet));
        match parent {
            TPtr::Tag(q) => {
                if q < b.count {
                    if reads && g.is_protected {
                        lemma_main_sets(a, q, q);
                        lemma_read_inits(a, q);
                    }
                    lemma_add_node_ti(b, Some(q), g);
                    lemma_rel_add(b, d1, Some(q), d.bits[q as int], g, pw(n), pt(n));
                }
            },
            TPtr::Int => {
                if !new_is_cell(g) {
                    lemma_add_node_ti(b, None, g);
                    lemma_rel_add(b, d1, None, WBits { w: false, t: false, wild: true }, g, pw(n),
                        pt(n));
                }
            },
            TPtr::Unknown => {},
        }
    }
}

/// The places of the tags are those of `a`, and `t`'s node is `a`'s for the tags `ks`.
pub proof fn lemma_end_closure(a: AbsState, p: nat)
    requires ti(a), p < a.count,
    ensures ({
        let l = local_set(a, p);
        let f = end_foreign(a, p);
        forall|q: nat, x: nat| #![trigger a.nodes[q].ancestors.contains(x), l.contains(q)]
            #![trigger a.nodes[q].ancestors.contains(x), f.contains(x)]
            q < a.count && a.nodes[q].ancestors.contains(x) && x != q && a.nodes[q].protected
            && !a.nodes[x].cell ==> (l.contains(q) ==> l.contains(x)) && (f.contains(x)
            ==> l.contains(q) || f.contains(q))
    }),
{
    reveal(ti);
    reveal(end_foreign);
    let l = local_set(a, p);
    let f = end_foreign(a, p);
    assert forall|q: nat, x: nat| #![trigger a.nodes[q].ancestors.contains(x), l.contains(q)]
        #![trigger a.nodes[q].ancestors.contains(x), f.contains(x)]
        q < a.count && a.nodes[q].ancestors.contains(x) && x != q && a.nodes[q].protected
        && !a.nodes[x].cell implies (l.contains(q) ==> l.contains(x)) && (f.contains(x)
        ==> l.contains(q) || f.contains(q)) by {
        assert(x <= q);
        assert(node_ok(a.nodes[q]));
        if l.contains(q) {
            assert(a.nodes[p].ancestors.contains(q));
        }
        if f.contains(x) && !l.contains(q) {
            // `q` is not an ancestor of `p` (or `x` would be), nor a descendant of `p` (the
            // ancestors of `q` are a chain: `x` would be one of `p`, or below it), and it is in
            // the same tree as `x`, skipped only if `x` is.
            assert(!a.nodes[p].ancestors.contains(q));
            if desc_of(a, p, q) {
                assert(a.nodes[q].ancestors.contains(p));
                if x <= p {
                    assert(a.nodes[p].ancestors.contains(x));
                } else {
                    assert(a.nodes[x].ancestors.contains(p));
                    assert(desc_of(a, p, x));
                }
            }
            if end_skipped(a, p, q) {
                assert(a.nodes[x].main == a.nodes[q].main);
                assert forall|u: nat| #[trigger] a.nodes[x].ancestors.contains(u) implies u
                    > min_exposed(a, p) by {
                    assert(a.nodes[q].ancestors.contains(u));
                }
                assert(end_skipped(a, p, x));
            }
        }
    }
}

pub open spec fn drv_end(d: WDrv, p: nat) -> DOut {
    if p < d.bits.len() {
        lift(wm_end(d.m, d.bits[p as int], d.wtag == Some(p), d.ttag == Some(p)), d)
    } else {
        DOut::Ok(d)
    }
}

/// The protector end access of `p` leaves a tag of `p`'s path unchanged.
pub proof fn lemma_end_path(a: AbsState, p: nat, y: nat)
    requires
        ti(a), p < a.count, y < a.count, end_cond(a.nodes[p]),
        a.nodes[p].ancestors.contains(y),
    ensures
        kstep(of_node(a.nodes[y]), kof(local_set(a, p), end_foreign(a, p), y),
            a.nodes[p].perm == Perm::Active) == Some(of_node(a.nodes[y])),
{
    reveal(ti);
    reveal(end_foreign);
    assert(node_ok(a.nodes[y]));
    if !a.nodes[y].cell {
        if y == p {
            lemma_end_self_noop(of_node(a.nodes[p]));
        } else {
            assert(anc_ok(of_node(a.nodes[p]), of_node(a.nodes[y])));
            lemma_end_local_noop(of_node(a.nodes[p]), of_node(a.nodes[y]));
        }
    }
}

/// The relation after the watched tags whose protector ends are unprotected.
pub proof fn lemma_rel_unprotect(a: AbsState, d: WDrv, p: nat)
    requires ti(a), rel(a, d), p < a.count,
    ensures
        rel(set_node(a, p, unprotect(a.nodes[p])), WDrv { m: wm_unprot(d.m, d.wtag == Some(p),
            d.ttag == Some(p)), ..d }),
{
    reveal(rel);
    reveal(ti);
    let c = set_node(a, p, unprotect(a.nodes[p]));
    let d2 = WDrv { m: wm_unprot(d.m, d.wtag == Some(p), d.ttag == Some(p)), ..d };
    assert forall|t: nat| t < a.count && t != p implies #[trigger] c.nodes[t] == a.nodes[t] by {
        assert(a.nodes.dom().contains(t));
    }
    assert(c.nodes[p] == unprotect(a.nodes[p]));
    assert forall|x: nat| x < c.count implies #[trigger] bits_ok(c, d2, x) by {
        assert(bits_ok(a, d, x));
    }
    if d.wtag == Some(p) {
        lemma_of_unprotect(a.nodes[p]);
        lemma_dmg_unprotect(d.m.w->Some_0, of_node(a.nodes[p]));
    }
    if !d2.m.exposed {
        assert forall|x: nat| x < c.count implies !(#[trigger] c.nodes[x]).exposed by {
            if x != p { assert(c.nodes[x] == a.nodes[x]); }
        }
    }
}

/// The protector end access of `p` and `w`: when `t` is `p` the monitor applies the access as
/// the tree does; otherwise the tree's access is a no-op for `w` or a foreign one the monitor
/// skips.
pub proof fn lemma_end_w(a: AbsState, d: WDrv, p: nat)
    requires ti(a), rel(a, d), p < a.count, end_cond(a.nodes[p]), a.nodes[p].main, d.wtag is Some,
    ensures ({
        let y = d.wtag->Some_0;
        let k = a.nodes[p].perm == Perm::Active;
        let ks = kstep(of_node(a.nodes[y]), kof(local_set(a, p), end_foreign(a, p), y), k);
        let r = wm_end_access(d.m, d.bits[p as int], d.ttag == Some(p));
        &&& y < a.count
        &&& d.ttag == Some(p) && r is Ub ==> ks is None
        &&& d.ttag == Some(p) && r is Ok && ks is Some ==> r->Ok_0.w is Some
            && dmg_le(r->Ok_0.w->Some_0, ks->Some_0)
        &&& d.ttag != Some(p) && ks is Some ==> dmg_le(d.m.w->Some_0, ks->Some_0)
        &&& d.ttag == Some(p) && !d.m.exposed ==> !(r is Unsup)
    }),
{
    reveal(rel);
    reveal(ti);
    reveal(end_foreign);
    let y = d.wtag->Some_0;
    let k = a.nodes[p].perm == Perm::Active;
    let l = local_set(a, p);
    let f = end_foreign(a, p);
    let sy = of_node(a.nodes[y]);
    let ks = kstep(sy, kof(l, f, y), k);
    assert(node_ok(a.nodes[y]));
    assert(node_ok(a.nodes[p]));
    assert(bits_ok(a, d, p));
    if d.ttag == Some(p) {
        lemma_summ_end(d.m.t->Open_0, of_node(a.nodes[p]));
    }
    if a.nodes[p].ancestors.contains(y) {
        lemma_end_path(a, p, y);
        if !a.nodes[y].cell {
            assert(l.contains(y));
            lemma_dmg_local_noop(d.m.w->Some_0, sy, k);
        }
    } else if desc_of(a, p, y) {
        assert(!l.contains(y)) by {
            if l.contains(y) { assert(y <= p); assert(p <= y); }
        }
        assert(!f.contains(y));
    } else if !a.nodes[y].cell {
        if !(!d.m.w_main && d.m.exposed) {
            if end_skipped(a, p, y) {
                let v = choose|v: nat| #[trigger] exposed_mine(a, p, v);
                assert(v < a.count);
            }
            assert(f.contains(y));
            assert(!l.contains(y));
            if ks is Some {
                lemma_dmg_step(d.m.w->Some_0, sy, false, k);
                lemma_dmg_skip(d.m.w->Some_0, sy, k);
            } else {
                if w_step(d.m.w->Some_0, false, k) is Some {
                    if w_step(sy, false, k) is Some {
                        lemma_dmg_step(d.m.w->Some_0, sy, false, k);
                    }
                }
            }
        } else {
            if kof(l, f, y) is F && ks is Some {
                lemma_dmg_skip(d.m.w->Some_0, sy, k);
            }
        }
    } else {
        assert(!l.contains(y));
        assert(!f.contains(y));
    }
}

/// The protector end access of `p` keeps the summary of `t` when `t` is not `p`.
pub proof fn lemma_end_t(a: AbsState, d: WDrv, p: nat)
    requires
        ti(a), rel(a, d), p < a.count, end_cond(a.nodes[p]), a.nodes[p].main, d.ttag is Some,
        d.ttag != Some(p), d.m.t is Open,
    ensures ({
        let z = d.ttag->Some_0;
        let k = a.nodes[p].perm == Perm::Active;
        let ks = kstep(of_node(a.nodes[z]), kof(local_set(a, p), end_foreign(a, p), z), k);
        &&& z < a.count
        &&& ks is Some ==> summ_ok(d.m.t->Open_0, ks->Some_0)
    }),
{
    reveal(rel);
    reveal(ti);
    reveal(end_foreign);
    let z = d.ttag->Some_0;
    let k = a.nodes[p].perm == Perm::Active;
    let l = local_set(a, p);
    let f = end_foreign(a, p);
    let ks = kstep(of_node(a.nodes[z]), kof(l, f, z), k);
    assert(node_ok(a.nodes[z]));
    if a.nodes[p].ancestors.contains(z) {
        lemma_end_path(a, p, z);
    } else if ks is Some && kof(l, f, z) is F {
        lemma_summ_foreign(d.m.t->Open_0, of_node(a.nodes[z]), k);
    } else if ks is Some && kof(l, f, z) is L {
        assert(a.nodes[p].ancestors.contains(z));
    }
}

/// The facts of the relation the protector end needs about `t`.
pub proof fn lemma_rel_t_end(a: AbsState, d: WDrv, p: nat)
    requires ti(a), rel(a, d), p < a.count, end_cond(a.nodes[p]),
    ensures
        d.ttag == Some(p) ==> d.m.t is Open && !(d.m.t->Open_0 is Nothing) && d.m.t->Open_1
            == a.nodes[p].main && (d.m.t->Open_0 is Written) == (a.nodes[p].perm == Perm::Active)
            && summ_ok(d.m.t->Open_0, of_node(a.nodes[p])),
        a.nodes[p].ancestors.contains(p),
{
    reveal(rel);
    reveal(ti);
    assert(node_ok(a.nodes[p]));
    if d.ttag == Some(p) {
        lemma_summ_end(d.m.t->Open_0, of_node(a.nodes[p]));
    }
}

/// The protector end access of `p`, of the allocation's tree, when it happens.
pub proof fn lemma_sim_end_main(a: AbsState, d: WDrv, p: nat)
    requires ti(a), rel(a, d), p < a.count, end_cond(a.nodes[p]), a.nodes[p].main,
    ensures ({
        let l = local_set(a, p);
        let f = end_foreign(a, p);
        let k = a.nodes[p].perm == Perm::Active;
        let o = tapply(a, l, f, k);
        let r = wm_end_access(d.m, d.bits[p as int], d.ttag == Some(p));
        &&& r is Ub ==> o is None
        &&& !d.m.exposed ==> !(r is Unsup)
        &&& o is Some && !d.m.exposed ==> r is Ok
        &&& o is Some && r is Ok ==> rel(o->Some_0, WDrv { m: r->Ok_0, ..d }) && ti(o->Some_0)
    }),
{
    let l = local_set(a, p);
    let f = end_foreign(a, p);
    let k = a.nodes[p].perm == Perm::Active;
    let o = tapply(a, l, f, k);
    let r = wm_end_access(d.m, d.bits[p as int], d.ttag == Some(p));
    lemma_tapply(a, l, f, k);
    lemma_rel_t_end(a, d, p);
    lemma_rel_basic(a, d);
    lemma_end_path(a, p, p);
    lemma_apply_step(a, l, f, p, k);
    if d.wtag is Some {
        lemma_end_w(a, d, p);
        let y = d.wtag->Some_0;
        lemma_apply_step(a, l, f, y, k);
    }
    if d.ttag is Some && d.ttag != Some(p) && d.m.t is Open {
        lemma_end_t(a, d, p);
        let z = d.ttag->Some_0;
        lemma_apply_step(a, l, f, z, k);
    }
    if o is Some {
        let b = o->Some_0;
        lemma_end_closure(a, p);
        lemma_tapply_ti(a, l, f, k);
        if r is Ok {
            let d2 = WDrv { m: r->Ok_0, ..d };
            assert forall|t: nat| t < a.count implies same_place(#[trigger] b.nodes[t], a.nodes[t]) by {
                assert(apply_step(a, l, f, t, k) is Some);
            }
            if d.wtag is Some {
                let y = d.wtag->Some_0;
                assert(apply_step(a, l, f, y, k) is Some);
            }
            if d.ttag is Some && d.ttag != Some(p) && d.m.t is Open {
                let z = d.ttag->Some_0;
                assert(apply_step(a, l, f, z, k) is Some);
            }
            lemma_rel_perms(a, b, d, d2);
        }
    }
}

pub proof fn lemma_sim_end(a: AbsState, d: WDrv, p: nat)
    requires ti(a), rel(a, d),
    ensures
        sim_ok(a, d, tree_end(a, p), drv_end(d, p)),
        tree_end(a, p) is Unsup ==> d.ttag != Some(p) || drv_end(d, p) is Unsup,
{
    lemma_rel_basic(a, d);
    if p < a.count {
        let sp = a.nodes[p];
        let is_w = d.wtag == Some(p);
        let is_t = d.ttag == Some(p);
        if !end_cond(sp) {
            reveal(rel);
            reveal(ti);
            assert(node_ok(sp));
            if is_t && d.m.t is Open {
                lemma_summ_end(d.m.t->Open_0, of_node(sp));
            }
            assert(wm_end_access(d.m, d.bits[p as int], is_t) == WOut::Ok(d.m));
            lemma_unprotect_ti(a, p);
            lemma_rel_unprotect(a, d, p);
        } else if !sp.main {
            lemma_rel_t_end(a, d, p);
        } else {
            lemma_rel_t_end(a, d, p);
            lemma_sim_end_main(a, d, p);
            let l = local_set(a, p);
            let f = end_foreign(a, p);
            let k = sp.perm == Perm::Active;
            let o = tapply(a, l, f, k);
            let r = wm_end_access(d.m, d.bits[p as int], is_t);
            if o is Some && r is Ok {
                let b = o->Some_0;
                let d1 = WDrv { m: r->Ok_0, ..d };
                lemma_rel_basic(b, d1);
                lemma_unprotect_ti(b, p);
                lemma_rel_unprotect(b, d1, p);
            }
        }
    }
}

pub proof fn lemma_sim_dealloc(a: AbsState, d: WDrv, p: TPtr)
    requires ti(a), rel(a, d),
    ensures
        sim_ok(a, d, tree_dealloc(a, p), lift(wm_dealloc(d.m, wptr(d, p)), d)),
        tree_dealloc(a, p) is Unsup ==> lift(wm_dealloc(d.m, wptr(d, p)), d) is Unsup,
{
    lemma_sim_access(a, d, p, true);
    let o = tree_access(a, p, true);
    let wo = wm_access(d.m, wptr(d, p), true);
    if o is Ok && wo is Ok && wo->Ok_0.w is Some {
        let m = o->Ok_0;
        let d2 = WDrv { m: wo->Ok_0, ..d };
        assert(rel(m, d2));
        reveal(rel);
        let y = d2.wtag->Some_0;
        if strong_init(wo->Ok_0.w->Some_0) {
            let n = m.nodes[y];
            assert(n.protected && n.strong && n.initialized && !n.cell);
            assert(strong_ub(m));
        }
    }
}

pub proof fn lemma_sim_expose(a: AbsState, d: WDrv, p: TPtr)
    requires ti(a), rel(a, d),
    ensures sim_ok(a, d, tree_expose(a, p), DOut::Ok(WDrv { m: wm_expose(d.m, wptr(d, p)), ..d })),
{
    reveal(rel);
    let d2 = WDrv { m: wm_expose(d.m, wptr(d, p)), ..d };
    match p {
        TPtr::Tag(e) => {
            if e < a.count {
                lemma_expose_ti(a, e);
                let x = e;
                let c = set_node(a, x, Node { exposed: true, ..a.nodes[x] });
                reveal(ti);
                assert forall|t: nat| t < a.count && t != x implies #[trigger] c.nodes[t]
                    == a.nodes[t] by {
                    assert(a.nodes.dom().contains(t));
                }
                assert forall|t: nat| t < c.count implies #[trigger] bits_ok(c, d2, t) by {
                    assert(bits_ok(a, d, t));
                }
                assert(rel(c, d2));
            } else {
                let c = AbsState { unknown_exposed: true, ..a };
                assert forall|t: nat| t < c.count implies #[trigger] bits_ok(c, d2, t) by {
                    assert(bits_ok(a, d, t));
                }
                reveal(ti);
                assert(ti(c));
            }
        },
        TPtr::Int => {},
        TPtr::Unknown => {
            let c = AbsState { unknown_exposed: true, ..a };
            assert forall|t: nat| t < c.count implies #[trigger] bits_ok(c, d2, t) by {
                assert(bits_ok(a, d, t));
            }
            reveal(ti);
            assert(ti(c));
        },
    }
}

pub proof fn lemma_sim_step(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, a: AbsState,
    d: WDrv, ev: TEv)
    requires ti(a), rel(a, d),
    ensures
        sim_ok(a, d, tree_step(a, ev), drv_step(pw, pt, d, ev)),
        !(ev is EndProt) && tree_step(a, ev) is Unsup ==> drv_step(pw, pt, d, ev) is Unsup,
        ev is EndProt && tree_step(a, ev) is Unsup ==> d.ttag != Some(ev->EndProt_0)
            || drv_step(pw, pt, d, ev) is Unsup,
        drv_step(pw, pt, d, ev) is Ok && !(ev is Expose) ==> drv_step(pw, pt, d, ev)->Ok_0.m.exposed
            == d.m.exposed,
{
    match ev {
        TEv::Retag(p, g) => lemma_sim_retag(pw, pt, a, d, p, g),
        TEv::Access(p, w) => lemma_sim_access(a, d, p, w),
        TEv::EndProt(t) => {
            assert(drv_step(pw, pt, d, ev) == drv_end(d, t));
            lemma_sim_end(a, d, t);
        },
        TEv::Dealloc(p) => lemma_sim_dealloc(a, d, p),
        TEv::Expose(p) => lemma_sim_expose(a, d, p),
    }
}


// ---------------------------------------------------------------------------------------------
// Runs
// ---------------------------------------------------------------------------------------------

/// The run has no `Expose` event.
pub open spec fn no_expose(evs: Seq<TEv>) -> bool {
    forall|i: int| 0 <= i < evs.len() ==> !(#[trigger] evs[i] is Expose)
}

pub proof fn lemma_rel_init(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool)
    ensures rel(tree_init(), drv_init(pw, pt)), ti(tree_init()),
{
    reveal(rel);
    lemma_ti_init();
    let a = tree_init();
    let d = drv_init(pw, pt);
    assert(a.nodes[0] == root_node());
    assert forall|x: nat| x < a.count implies #[trigger] bits_ok(a, d, x) by {
        assert(x == 0);
    }
    assert forall|x: nat| x < a.count implies !(#[trigger] a.nodes[x]).exposed by {
        assert(x == 0);
    }
}

/// Only an `Expose` event makes the watched monitor record an exposure.
pub proof fn lemma_drv_exposed(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, d: WDrv, ev: TEv)
    requires drv_step(pw, pt, d, ev) is Ok, !(ev is Expose),
    ensures drv_step(pw, pt, d, ev)->Ok_0.m.exposed == d.m.exposed,
{
}

pub proof fn lemma_no_expose_run(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, evs: Seq<TEv>)
    requires drv_ok(pw, pt, evs), no_expose(evs),
    ensures !drv_run(pw, pt, evs)->Ok_0.m.exposed,
    decreases evs.len(),
{
    if evs.len() > 0 {
        let pre = evs.drop_last();
        assert(no_expose(pre)) by {
            assert forall|i: int| 0 <= i < pre.len() implies !(#[trigger] pre[i] is Expose) by {
                assert(pre[i] == evs[i]);
            }
        }
        assert(drv_ok(pw, pt, pre));
        lemma_no_expose_run(pw, pt, pre);
        assert(!(evs[evs.len() - 1] is Expose));
        lemma_drv_exposed(pw, pt, drv_run(pw, pt, pre)->Ok_0, evs.last());
    }
}

/// Every watched monitor follows the tree along a run.
pub proof fn lemma_sim_run(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, evs: Seq<TEv>)
    ensures
        tree_ok(evs) ==> !(drv_run(pw, pt, evs) is Ub),
        tree_ok(evs) && no_expose(evs) ==> drv_ok(pw, pt, evs),
        tree_ok(evs) && drv_ok(pw, pt, evs) ==> rel(tree_run(evs)->Ok_0, drv_run(pw, pt, evs)->Ok_0)
            && ti(tree_run(evs)->Ok_0),
    decreases evs.len(),
{
    if evs.len() == 0 {
        lemma_rel_init(pw, pt);
    } else {
        let pre = evs.drop_last();
        let ev = evs.last();
        lemma_sim_run(pw, pt, pre);
        if tree_run(pre) is Ok {
            let a = tree_run(pre)->Ok_0;
            if no_expose(evs) {
                assert(no_expose(pre)) by {
                    assert forall|i: int| 0 <= i < pre.len() implies !(#[trigger] pre[i] is Expose) by {
                        assert(pre[i] == evs[i]);
                    }
                }
            }
            if drv_run(pw, pt, pre) is Ok {
                let d = drv_run(pw, pt, pre)->Ok_0;
                lemma_sim_step(pw, pt, a, d, ev);
                if no_expose(evs) {
                    lemma_no_expose_run(pw, pt, pre);
                }
            }
        }
    }
}

/// A run that is not `Ok` stays so.
pub proof fn lemma_tree_prefix(evs: Seq<TEv>)
    requires evs.len() > 0, tree_ok(evs),
    ensures tree_ok(evs.drop_last()),
{
}

pub proof fn lemma_drv_prefix(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, evs: Seq<TEv>)
    requires evs.len() > 0, drv_ok(pw, pt, evs),
    ensures drv_ok(pw, pt, evs.drop_last()),
{
}


// =============================================================================================
// Part 7. Completeness: some watched monitor follows each tag exactly
// =============================================================================================

pub open spec fn tag_of(w: nat, n: nat) -> Option<nat> {
    if w < n { Some(w) } else { None }
}

/// With the choice `fixed(w)`, the watched tag is `w` once it exists.
pub proof fn lemma_fixed_tags(w: nat, t: nat, evs: Seq<TEv>)
    requires tree_ok(evs), drv_ok(fixed(w), fixed(t), evs),
    ensures
        drv_run(fixed(w), fixed(t), evs)->Ok_0.wtag == tag_of(w, drv_run(fixed(w), fixed(t),
            evs)->Ok_0.bits.len()),
        drv_run(fixed(w), fixed(t), evs)->Ok_0.ttag == tag_of(t, drv_run(fixed(w), fixed(t),
            evs)->Ok_0.bits.len()),
    decreases evs.len(),
{
    let pw = fixed(w);
    let pt = fixed(t);
    if evs.len() > 0 {
        let pre = evs.drop_last();
        let ev = evs.last();
        lemma_tree_prefix(evs);
        lemma_drv_prefix(pw, pt, evs);
        lemma_fixed_tags(w, t, pre);
        lemma_sim_run(pw, pt, pre);
        let d = drv_run(pw, pt, pre)->Ok_0;
        let a = tree_run(pre)->Ok_0;
        lemma_rel_basic(a, d);
        assert(pw(d.bits.len()) == (d.bits.len() == w));
        assert(pt(d.bits.len()) == (d.bits.len() == t));
    }
}

/// The protector end access of `p` is foreign to `x` and changes it.
pub open spec fn end_changes(a: AbsState, p: nat, x: nat) -> bool {
    &&& p < a.count
    &&& x < a.count
    &&& end_cond(a.nodes[p])
    &&& a.nodes[p].main
    &&& kof(local_set(a, p), end_foreign(a, p), x) is F
    &&& w_foreign(of_node(a.nodes[x]), a.nodes[p].perm == Perm::Active) is Some
    &&& w_foreign(of_node(a.nodes[x]), a.nodes[p].perm == Perm::Active)->Some_0 != of_node(
        a.nodes[x])
}

/// The witness for tag `x`: the protected tag whose protector end access changed `x` last
/// (`x` itself if none did). Watching `x` with it as `t` follows `x` exactly.
pub open spec fn crit(evs: Seq<TEv>, x: nat) -> nat
    decreases evs.len(),
{
    if evs.len() == 0 {
        x
    } else {
        let pre = evs.drop_last();
        if tree_run(pre) is Ok && evs.last() is EndProt && end_changes(tree_run(pre)->Ok_0,
            evs.last()->EndProt_0, x) {
            evs.last()->EndProt_0
        } else {
            crit(pre, x)
        }
    }
}

pub proof fn lemma_exact_access(a: AbsState, d: WDrv, p: TPtr, wr: bool, x: nat)
    requires
        ti(a), rel(a, d), d.wtag == Some(x), d.m.w == Some(of_node(a.nodes[x])),
        tree_access(a, p, wr) is Ok, wm_access(d.m, wptr(d, p), wr) is Ok,
    ensures
        wm_access(d.m, wptr(d, p), wr)->Ok_0.w == Some(of_node(tree_access(a, p, wr)->Ok_0.nodes[x])),
{
    lemma_sim_access(a, d, p, wr);
    lemma_rel_basic(a, d);
    let e = p->Tag_0;
    lemma_main_sets(a, e, e);
    assert(bits_ok(a, d, e));
    lemma_w_main(a, d, e, x, wr);
    let l = local_set(a, eff(a, e));
    let f = foreign_set(a, eff(a, e));
    lemma_tapply(a, l, f, wr);
}

pub proof fn lemma_exact_retag(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, a: AbsState,
    d: WDrv, parent: TPtr, g: Retag, x: nat)
    requires
        ti(a), rel(a, d), d.wtag == Some(x), d.m.w == Some(of_node(a.nodes[x])),
        tree_retag(a, parent, g) is Ok, drv_retag(pw, pt, d, parent, g) is Ok,
    ensures
        drv_retag(pw, pt, d, parent, g)->Ok_0.m.w == Some(of_node(tree_retag(a, parent,
            g)->Ok_0.nodes[x])),
{
    lemma_rel_basic(a, d);
    let reads = g.covers && !new_is_cell(g);
    if reads {
        lemma_sim_access(a, d, parent, false);
        lemma_exact_access(a, d, parent, false, x);
    }
    let b = if reads { tree_access(a, parent, false)->Ok_0 } else { a };
    let m1 = if reads { wm_access(d.m, wptr(d, parent), false)->Ok_0 } else { d.m };
    let d1 = WDrv { m: m1, ..d };
    assert(rel(b, d1) && ti(b));
    lemma_rel_basic(b, d1);
    match parent {
        TPtr::Tag(q) => {
            if q < b.count {
                if reads && g.is_protected {
                    lemma_main_sets(a, q, q);
                    lemma_read_inits(a, q);
                }
                lemma_add_node_ti(b, Some(q), g);
            }
        },
        TPtr::Int => {
            if !new_is_cell(g) {
                lemma_add_node_ti(b, None, g);
            }
        },
        TPtr::Unknown => {},
    }
}

/// The protector end access of `p`, followed exactly for `w` when `w` is the tree's tag: the
/// access does not change `w` unless it is `t`'s and then the monitor applies it.
pub proof fn lemma_exact_end(a: AbsState, d: WDrv, p: nat, x: nat)
    requires
        ti(a), rel(a, d), d.wtag == Some(x), d.m.w == Some(of_node(a.nodes[x])),
        tree_end(a, p) is Ok, drv_end(d, p) is Ok,
        !end_changes(a, p, x) || d.ttag == Some(p),
    ensures drv_end(d, p)->Ok_0.m.w == Some(of_node(tree_end(a, p)->Ok_0.nodes[x])),
{
    reveal(rel);
    reveal(ti);
    reveal(end_foreign);
    if p < a.count {
        let sp = a.nodes[p];
        let is_t = d.ttag == Some(p);
        assert(node_ok(sp));
        assert(node_ok(a.nodes[x]));
        assert(bits_ok(a, d, p));
        if is_t && d.m.t is Open {
            lemma_summ_end(d.m.t->Open_0, of_node(sp));
        }
        if !end_cond(sp) {
            assert(wm_end_access(d.m, d.bits[p as int], is_t) == WOut::Ok(d.m));
            let c = set_node(a, p, unprotect(sp));
            assert(a.nodes.dom().contains(x));
            if x == p {
                lemma_of_unprotect(sp);
            }
        } else {
            let l = local_set(a, p);
            let f = end_foreign(a, p);
            let k = sp.perm == Perm::Active;
            lemma_tapply(a, l, f, k);
            let b = tapply(a, l, f, k)->Some_0;
            lemma_apply_step(a, l, f, x, k);
            assert(apply_step(a, l, f, x, k) is Some);
            let sx = of_node(a.nodes[x]);
            if a.nodes[p].ancestors.contains(x) {
                lemma_end_path(a, p, x);
            } else if desc_of(a, p, x) {
                assert(!l.contains(x)) by {
                    if l.contains(x) { assert(x <= p); assert(p <= x); }
                }
            } else if !a.nodes[x].cell {
                if is_t && !(!d.m.w_main && d.m.exposed) {
                    if end_skipped(a, p, x) {
                        let v = choose|v: nat| #[trigger] exposed_mine(a, p, v);
                        assert(v < a.count);
                    }
                    assert(f.contains(x));
                }
            }
            assert(b.nodes.dom().contains(p));
            assert(b.nodes.dom().contains(x));
            if x == p {
                lemma_end_path(a, p, p);
                lemma_of_unprotect(b.nodes[p]);
            }
        }
    }
}

/// When the protector end access of `t` changes `w`, the monitor that watches `t` gets `w`
/// exactly, from any state below the tree's in the order.
pub proof fn lemma_switch(a: AbsState, d: WDrv, p: nat, x: nat)
    requires
        ti(a), rel(a, d), d.wtag == Some(x), d.ttag == Some(p), end_changes(a, p, x),
        tree_end(a, p) is Ok, drv_end(d, p) is Ok,
    ensures drv_end(d, p)->Ok_0.m.w == Some(of_node(tree_end(a, p)->Ok_0.nodes[x])),
{
    reveal(rel);
    reveal(ti);
    reveal(end_foreign);
    let sp = a.nodes[p];
    let l = local_set(a, p);
    let f = end_foreign(a, p);
    let k = sp.perm == Perm::Active;
    assert(node_ok(sp));
    assert(bits_ok(a, d, p));
    lemma_summ_end(d.m.t->Open_0, of_node(sp));
    assert(!a.nodes[p].ancestors.contains(x));
    assert(!desc_of(a, p, x));
    assert(x != p);
    lemma_dmg_switch(d.m.w->Some_0, of_node(a.nodes[x]), k);
    lemma_tapply(a, l, f, k);
    let b = tapply(a, l, f, k)->Some_0;
    lemma_apply_step(a, l, f, x, k);
    assert(apply_step(a, l, f, x, k) is Some);
    assert(b.nodes.dom().contains(x));
}

pub proof fn lemma_exact_dealloc(a: AbsState, d: WDrv, p: TPtr, x: nat)
    requires
        ti(a), rel(a, d), d.wtag == Some(x), d.m.w == Some(of_node(a.nodes[x])),
        tree_dealloc(a, p) is Ok, wm_dealloc(d.m, wptr(d, p)) is Ok,
    ensures wm_dealloc(d.m, wptr(d, p))->Ok_0.w == Some(of_node(tree_dealloc(a, p)->Ok_0.nodes[x])),
{
    lemma_exact_access(a, d, p, true, x);
}

pub proof fn lemma_exact_expose(a: AbsState, d: WDrv, p: TPtr, x: nat)
    requires ti(a), rel(a, d), d.wtag == Some(x), d.m.w == Some(of_node(a.nodes[x])),
    ensures
        tree_expose(a, p) is Ok,
        wm_expose(d.m, wptr(d, p)).w == Some(of_node(tree_expose(a, p)->Ok_0.nodes[x])),
{
    lemma_rel_basic(a, d);
    match p {
        TPtr::Tag(e) => {
            if e < a.count {
                lemma_expose_ti(a, e);
            }
        },
        _ => {},
    }
}

pub proof fn lemma_exact_step(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, a: AbsState,
    d: WDrv, ev: TEv, x: nat)
    requires
        ti(a), rel(a, d), d.wtag == Some(x), d.m.w == Some(of_node(a.nodes[x])),
        tree_step(a, ev) is Ok, drv_step(pw, pt, d, ev) is Ok,
        ev is EndProt ==> !end_changes(a, ev->EndProt_0, x) || d.ttag == Some(ev->EndProt_0),
    ensures drv_step(pw, pt, d, ev)->Ok_0.m.w == Some(of_node(tree_step(a, ev)->Ok_0.nodes[x])),
{
    match ev {
        TEv::Retag(p, g) => lemma_exact_retag(pw, pt, a, d, p, g, x),
        TEv::Access(p, w) => lemma_exact_access(a, d, p, w, x),
        TEv::EndProt(t) => {
            assert(drv_step(pw, pt, d, ev) == drv_end(d, t));
            lemma_exact_end(a, d, t, x);
        },
        TEv::Dealloc(p) => lemma_exact_dealloc(a, d, p, x),
        TEv::Expose(p) => lemma_exact_expose(a, d, p, x),
    }
}

/// Only a retag creates a tag, one at a time.
pub proof fn lemma_count_step(a: AbsState, ev: TEv)
    requires ti(a), tree_step(a, ev) is Ok,
    ensures
        tree_step(a, ev)->Ok_0.count == a.count || (ev is Retag && tree_step(a, ev)->Ok_0.count
            == a.count + 1),
{
    match ev {
        TEv::Retag(p, g) => {
            let reads = g.covers && !new_is_cell(g);
            if reads {
                match p {
                    TPtr::Tag(e) => {
                        if e < a.count && a.nodes[eff(a, e)].main {
                            lemma_tapply(a, local_set(a, eff(a, e)), foreign_set(a, eff(a, e)),
                                false);
                        } else if e < a.count {
                            reveal(tree_wild);
                            reveal(tapply);
                        }
                    },
                    TPtr::Int => {
                        reveal(tree_wild);
                        reveal(tapply);
                    },
                    TPtr::Unknown => {},
                }
            }
        },
        TEv::Access(p, w) => {
            reveal(tree_wild);
            reveal(tapply);
        },
        TEv::EndProt(t) => {
            reveal(tapply);
        },
        TEv::Dealloc(p) => {
            reveal(tree_wild);
            reveal(tapply);
        },
        TEv::Expose(p) => {},
    }
}

/// The retag that creates the watched tag gives the monitor its exact state.
pub proof fn lemma_new_exact(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, a: AbsState,
    d: WDrv, parent: TPtr, g: Retag)
    requires
        ti(a), rel(a, d), d.wtag is None, pw(a.count),
        tree_retag(a, parent, g) is Ok, tree_retag(a, parent, g)->Ok_0.count == a.count + 1,
        drv_retag(pw, pt, d, parent, g) is Ok,
    ensures
        drv_retag(pw, pt, d, parent, g)->Ok_0.m.w == Some(of_node(tree_retag(a, parent,
            g)->Ok_0.nodes[a.count])),
{
    lemma_rel_basic(a, d);
    let reads = g.covers && !new_is_cell(g);
    if reads {
        lemma_sim_access(a, d, parent, false);
    }
    let b = if reads { tree_access(a, parent, false)->Ok_0 } else { a };
    let m1 = if reads { wm_access(d.m, wptr(d, parent), false)->Ok_0 } else { d.m };
    let d1 = WDrv { m: m1, ..d };
    if reads {
        lemma_count_step(a, TEv::Access(parent, false));
        assert(tree_step(a, TEv::Access(parent, false)) == tree_access(a, parent, false));
    }
    assert(b.count == a.count);
    assert(m1.w is None);
    match parent {
        TPtr::Tag(q) => {
            assert(q < b.count);
            if reads && g.is_protected {
                lemma_main_sets(a, q, q);
                lemma_read_inits(a, q);
            }
            lemma_add_node_ti(b, Some(q), g);
            assert(of_node(new_node(b, Some(q), b.count, g)) == new_wnode(g));
        },
        TPtr::Int => {
            assert(!new_is_cell(g));
            lemma_add_node_ti(b, None, g);
            assert(of_node(new_node(b, None, b.count, g)) == new_wnode(g));
        },
        TPtr::Unknown => {},
    }
}

/// Every watched monitor accepts the run.
pub open spec fn all_ok(evs: Seq<TEv>) -> bool {
    forall|w: nat, t: nat| #[trigger] drv_ok(fixed(w), fixed(t), evs)
}

pub open spec fn exact_at(evs: Seq<TEv>, x: nat) -> bool {
    drv_run(fixed(x), fixed(crit(evs, x)), evs)->Ok_0.m.w == Some(of_node(tree_run(evs)->Ok_0.nodes[x]))
}

pub proof fn lemma_all_ok_prefix(evs: Seq<TEv>)
    requires evs.len() > 0, all_ok(evs),
    ensures all_ok(evs.drop_last()),
{
    assert forall|w: nat, t: nat| #[trigger] drv_ok(fixed(w), fixed(t), evs.drop_last()) by {
        assert(drv_ok(fixed(w), fixed(t), evs));
        lemma_drv_prefix(fixed(w), fixed(t), evs);
    }
}

/// When every monitor accepts the run, for each tag `x` the monitor that watches `x`, with
/// `crit(evs, x)` as `t`, has `x`'s exact state.
pub proof fn lemma_exact_run(evs: Seq<TEv>)
    requires tree_ok(evs), all_ok(evs),
    ensures forall|x: nat| x < tree_run(evs)->Ok_0.count ==> #[trigger] exact_at(evs, x),
    decreases evs.len(),
{
    if evs.len() == 0 {
        assert forall|x: nat| x < tree_run(evs)->Ok_0.count implies #[trigger] exact_at(evs, x) by {
            assert(x == 0);
            assert(tree_init().nodes[0] == root_node());
        }
    } else {
        let pre = evs.drop_last();
        let ev = evs.last();
        lemma_tree_prefix(evs);
        lemma_all_ok_prefix(evs);
        lemma_exact_run(pre);
        let a = tree_run(pre)->Ok_0;
        let a2 = tree_run(evs)->Ok_0;
        lemma_sim_run(fixed(0), fixed(0), pre);
        assert(drv_ok(fixed(0), fixed(0), pre));
        lemma_count_step(a, ev);
        assert forall|x: nat| x < a2.count implies #[trigger] exact_at(evs, x) by {
            let t0 = crit(pre, x);
            let t1 = crit(evs, x);
            if x < a.count {
                if t1 == t0 {
                    let pw = fixed(x);
                    let pt = fixed(t0);
                    assert(drv_ok(pw, pt, pre));
                    assert(drv_ok(pw, pt, evs));
                    assert(exact_at(pre, x));
                    lemma_sim_run(pw, pt, pre);
                    lemma_fixed_tags(x, t0, pre);
                    let d = drv_run(pw, pt, pre)->Ok_0;
                    lemma_rel_basic(a, d);
                    if ev is EndProt && end_changes(a, ev->EndProt_0, x) {
                        assert(t1 == ev->EndProt_0);
                    }
                    lemma_exact_step(pw, pt, a, d, ev, x);
                } else {
                    let p = ev->EndProt_0;
                    assert(ev is EndProt && end_changes(a, p, x));
                    let pw = fixed(x);
                    let pt = fixed(p);
                    assert(drv_ok(pw, pt, pre));
                    assert(drv_ok(pw, pt, evs));
                    lemma_sim_run(pw, pt, pre);
                    lemma_fixed_tags(x, p, pre);
                    let d = drv_run(pw, pt, pre)->Ok_0;
                    lemma_rel_basic(a, d);
                    assert(drv_step(pw, pt, d, ev) == drv_end(d, p));
                    lemma_switch(a, d, p, x);
                }
            } else {
                assert(x == a.count);
                assert(ev is Retag);
                let pw = fixed(x);
                let pt = fixed(t1);
                assert(t1 == t0);
                assert(drv_ok(pw, pt, pre));
                assert(drv_ok(pw, pt, evs));
                lemma_sim_run(pw, pt, pre);
                lemma_fixed_tags(x, t1, pre);
                let d = drv_run(pw, pt, pre)->Ok_0;
                lemma_rel_basic(a, d);
                assert(pw(a.count));
                lemma_new_exact(pw, pt, a, d, ev->Retag_0, ev->Retag_1);
            }
        }
    }
}


// ---------------------------------------------------------------------------------------------
// The event where the tree rejects
// ---------------------------------------------------------------------------------------------

/// An access the tree rejects with undefined behavior: the monitor that watches the tag that
/// rejects it, with its witness `t`, rejects it too.
pub proof fn lemma_fail_access(pre: Seq<TEv>, p: TPtr, wr: bool)
    requires
        tree_ok(pre), all_ok(pre),
        tree_access(tree_run(pre)->Ok_0, p, wr) is Ub,
    ensures
        exists|w: nat, t: nat| !(#[trigger] wm_access(drv_run(fixed(w), fixed(t), pre)->Ok_0.m,
            wptr(drv_run(fixed(w), fixed(t), pre)->Ok_0, p), wr) is Ok),
        no_expose(pre) ==> exists|w: nat, t: nat| #[trigger] wm_access(drv_run(fixed(w), fixed(t),
            pre)->Ok_0.m, wptr(drv_run(fixed(w), fixed(t), pre)->Ok_0, p), wr) is Ub,
{
    let a = tree_run(pre)->Ok_0;
    let e = p->Tag_0;
    if p is Tag && e < a.count && a.nodes[eff(a, e)].main {
        let l = local_set(a, eff(a, e));
        let f = foreign_set(a, eff(a, e));
        lemma_tapply(a, l, f, wr);
        let y = choose|y: nat| y < a.count && !(#[trigger] apply_step(a, l, f, y, wr) is Some);
        let t = crit(pre, y);
        let pw = fixed(y);
        let pt = fixed(t);
        assert(drv_ok(pw, pt, pre));
        lemma_sim_run(pw, pt, pre);
        lemma_fixed_tags(y, t, pre);
        let d = drv_run(pw, pt, pre)->Ok_0;
        lemma_rel_basic(a, d);
        lemma_exact_run(pre);
        assert(exact_at(pre, y));
        lemma_main_sets(a, e, e);
        assert(bits_ok(a, d, e));
        lemma_w_main(a, d, e, y, wr);
        lemma_apply_step(a, l, f, y, wr);
        assert(wm_access(d.m, wptr(d, p), wr) is Ub);
    } else {
        let pw = fixed(0);
        let pt = fixed(0);
        assert(drv_ok(pw, pt, pre));
        lemma_sim_run(pw, pt, pre);
        let d = drv_run(pw, pt, pre)->Ok_0;
        lemma_sim_access(a, d, p, wr);
        if no_expose(pre) {
            lemma_no_expose_run(pw, pt, pre);
        }
        if p is Tag && e < a.count {
            lemma_main_sets(a, e, e);
        }
        assert(!(wm_access(d.m, wptr(d, p), wr) is Ok));
        if no_expose(pre) {
            lemma_rel_basic(a, d);
            if p is Tag {
                lemma_main_sets(a, e, e);
                assert(bits_ok(a, d, e));
            }
            assert(wm_access(d.m, wptr(d, p), wr) is Ub);
        }
    }
}

/// A protector end access the tree rejects: the monitor that watches the rejecting tag with the
/// protected tag as `t` rejects it too.
pub proof fn lemma_end_fail(a: AbsState, d: WDrv, p: nat, y: nat)
    requires
        ti(a), rel(a, d), d.wtag == Some(y), d.ttag == Some(p), p < a.count, end_cond(a.nodes[p]),
        a.nodes[p].main,
        kof(local_set(a, p), end_foreign(a, p), y) is F,
        w_foreign(of_node(a.nodes[y]), a.nodes[p].perm == Perm::Active) is None,
    ensures
        !(drv_end(d, p) is Ok),
        !d.m.exposed ==> drv_end(d, p) is Ub,
{
    reveal(rel);
    reveal(ti);
    reveal(end_foreign);
    let k = a.nodes[p].perm == Perm::Active;
    assert(node_ok(a.nodes[p]));
    assert(bits_ok(a, d, p));
    lemma_summ_end(d.m.t->Open_0, of_node(a.nodes[p]));
    assert(!a.nodes[p].ancestors.contains(y));
    assert(!desc_of(a, p, y));
    lemma_dmg_foreign_none(d.m.w->Some_0, of_node(a.nodes[y]), k);
}

pub proof fn lemma_fail(evs: Seq<TEv>)
    requires evs.len() > 0, tree_ok(evs.drop_last()), !tree_ok(evs), all_ok(evs.drop_last()),
    ensures
        exists|w: nat, t: nat| !#[trigger] drv_ok(fixed(w), fixed(t), evs),
        tree_run(evs) is Ub && no_expose(evs.drop_last()) ==> exists|w: nat, t: nat|
            #[trigger] drv_run(fixed(w), fixed(t), evs) is Ub,
{
    let pre = evs.drop_last();
    let ev = evs.last();
    let a = tree_run(pre)->Ok_0;
    assert(tree_run(evs) == tree_step(a, ev));
    if tree_step(a, ev) is Unsup {
        let t = if ev is EndProt { ev->EndProt_0 } else { 0 };
        let pw = fixed(0);
        let pt = fixed(t);
        assert(drv_ok(pw, pt, pre));
        lemma_sim_run(pw, pt, pre);
        lemma_fixed_tags(0, t, pre);
        let d = drv_run(pw, pt, pre)->Ok_0;
        lemma_rel_basic(a, d);
        lemma_sim_step(pw, pt, a, d, ev);
        assert(!drv_ok(pw, pt, evs));
    } else {
        match ev {
            TEv::Access(p, wr) => {
                lemma_fail_access(pre, p, wr);
                let (w, t) = choose|w: nat, t: nat| !(#[trigger] wm_access(drv_run(fixed(w),
                    fixed(t), pre)->Ok_0.m, wptr(drv_run(fixed(w), fixed(t), pre)->Ok_0, p), wr)
                    is Ok);
                assert(drv_ok(fixed(w), fixed(t), pre));
                assert(!drv_ok(fixed(w), fixed(t), evs));
                if no_expose(pre) {
                    let (w2, t2) = choose|w: nat, t: nat| #[trigger] wm_access(drv_run(fixed(w),
                        fixed(t), pre)->Ok_0.m, wptr(drv_run(fixed(w), fixed(t), pre)->Ok_0, p),
                        wr) is Ub;
                    assert(drv_ok(fixed(w2), fixed(t2), pre));
                    assert(drv_run(fixed(w2), fixed(t2), evs) is Ub);
                }
            },
            TEv::Retag(p, g) => {
                lemma_fail_access(pre, p, false);
                let (w, t) = choose|w: nat, t: nat| !(#[trigger] wm_access(drv_run(fixed(w),
                    fixed(t), pre)->Ok_0.m, wptr(drv_run(fixed(w), fixed(t), pre)->Ok_0, p), false)
                    is Ok);
                assert(drv_ok(fixed(w), fixed(t), pre));
                assert(!drv_ok(fixed(w), fixed(t), evs));
                if no_expose(pre) {
                    let (w2, t2) = choose|w: nat, t: nat| #[trigger] wm_access(drv_run(fixed(w),
                        fixed(t), pre)->Ok_0.m, wptr(drv_run(fixed(w), fixed(t), pre)->Ok_0, p),
                        false) is Ub;
                    assert(drv_ok(fixed(w2), fixed(t2), pre));
                    assert(drv_run(fixed(w2), fixed(t2), evs) is Ub);
                }
            },
            TEv::Dealloc(p) => {
                if tree_access(a, p, true) is Ub {
                    lemma_fail_access(pre, p, true);
                    let (w, t) = choose|w: nat, t: nat| !(#[trigger] wm_access(drv_run(fixed(w),
                        fixed(t), pre)->Ok_0.m, wptr(drv_run(fixed(w), fixed(t), pre)->Ok_0, p),
                        true) is Ok);
                    assert(drv_ok(fixed(w), fixed(t), pre));
                    assert(!drv_ok(fixed(w), fixed(t), evs));
                    if no_expose(pre) {
                        let (w2, t2) = choose|w: nat, t: nat| #[trigger] wm_access(drv_run(
                            fixed(w), fixed(t), pre)->Ok_0.m, wptr(drv_run(fixed(w), fixed(t),
                            pre)->Ok_0, p), true) is Ub;
                        assert(drv_ok(fixed(w2), fixed(t2), pre));
                        assert(drv_run(fixed(w2), fixed(t2), evs) is Ub);
                    }
                } else {
                    let m = tree_access(a, p, true)->Ok_0;
                    assert(strong_ub(m));
                    let y = choose|y: nat| y < m.count && {
                        let n = #[trigger] m.nodes[y];
                        n.protected && n.strong && n.initialized && !n.cell
                    };
                    let pw = fixed(y);
                    let pt = fixed(y);
                    assert(drv_ok(pw, pt, pre));
                    lemma_sim_run(pw, pt, pre);
                    lemma_fixed_tags(y, y, pre);
                    let d = drv_run(pw, pt, pre)->Ok_0;
                    lemma_rel_basic(a, d);
                    lemma_sim_access(a, d, p, true);
                    lemma_count_step(a, TEv::Access(p, true));
                    assert(tree_step(a, TEv::Access(p, true)) == tree_access(a, p, true));
                    let wo = wm_access(d.m, wptr(d, p), true);
                    if wo is Ok {
                        let d1 = WDrv { m: wo->Ok_0, ..d };
                        reveal(rel);
                        assert(dmg_le(wo->Ok_0.w->Some_0, of_node(m.nodes[y])));
                    }
                    if no_expose(pre) {
                        lemma_no_expose_run(pw, pt, pre);
                    }
                    assert(!drv_ok(pw, pt, evs));
                    if no_expose(pre) {
                        assert(drv_run(pw, pt, evs) is Ub);
                    }
                }
            },
            TEv::EndProt(p) => {
                let l = local_set(a, p);
                let f = end_foreign(a, p);
                let k = a.nodes[p].perm == Perm::Active;
                assert(p < a.count && end_cond(a.nodes[p]) && a.nodes[p].main);
                lemma_tapply(a, l, f, k);
                let y = choose|y: nat| y < a.count && !(#[trigger] apply_step(a, l, f, y, k) is Some);
                lemma_apply_step(a, l, f, y, k);
                lemma_sim_run(fixed(0), fixed(0), pre);
                assert(drv_ok(fixed(0), fixed(0), pre));
                lemma_rel_basic(a, drv_run(fixed(0), fixed(0), pre)->Ok_0);
                if a.nodes[p].ancestors.contains(y) {
                    lemma_end_path(a, p, y);
                }
                if kof(l, f, y) is L {
                    reveal(ti);
                    assert(a.nodes[p].ancestors.contains(y));
                }
                let pw = fixed(y);
                let pt = fixed(p);
                assert(drv_ok(pw, pt, pre));
                lemma_sim_run(pw, pt, pre);
                lemma_fixed_tags(y, p, pre);
                let d = drv_run(pw, pt, pre)->Ok_0;
                lemma_rel_basic(a, d);
                lemma_end_fail(a, d, p, y);
                assert(drv_step(pw, pt, d, ev) == drv_end(d, p));
                if no_expose(pre) {
                    lemma_no_expose_run(pw, pt, pre);
                }
                assert(!drv_ok(pw, pt, evs));
                if no_expose(pre) {
                    assert(drv_run(pw, pt, evs) is Ub);
                }
            },
            TEv::Expose(p) => {
                let pw = fixed(0);
                let pt = fixed(0);
                assert(drv_ok(pw, pt, pre));
                lemma_sim_run(pw, pt, pre);
                let d = drv_run(pw, pt, pre)->Ok_0;
                lemma_sim_expose(a, d, p);
            },
        }
    }
}

// =============================================================================================
// The theorems
// =============================================================================================

/// Theorem 1 (no false alarm). For every choice of the watched tags, made lazily behind the
/// latches: if the tree semantics accepts a run, the watched monitor does not report undefined
/// behavior on it.
pub proof fn theorem_no_false_alarm(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool,
    evs: Seq<TEv>)
    ensures tree_ok(evs) ==> !(drv_run(pw, pt, evs) is Ub),
{
    lemma_sim_run(pw, pt, evs);
}

/// Theorem 2 (no missed failure). If the watched monitor accepts a run for every choice of `w`
/// and `t`, the tree semantics accepts it: undefined behavior, and every case the tree's checks
/// do not decide, is reported by some watched monitor.
pub proof fn theorem_complete(evs: Seq<TEv>)
    ensures all_ok(evs) ==> tree_ok(evs),
    decreases evs.len(),
{
    if evs.len() > 0 && all_ok(evs) {
        lemma_all_ok_prefix(evs);
        theorem_complete(evs.drop_last());
        if !tree_ok(evs) {
            lemma_fail(evs);
        }
    }
}

/// Theorem 3 (exact without exposure). In a run where no pointer is exposed before its last
/// event, if the tree semantics accepts it, so does the watched monitor for every choice.
pub proof fn theorem_exact(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, evs: Seq<TEv>)
    requires evs.len() > 0, no_expose(evs.drop_last()),
    ensures tree_ok(evs) ==> drv_ok(pw, pt, evs),
{
    let pre = evs.drop_last();
    if tree_ok(evs) {
        lemma_tree_prefix(evs);
        lemma_sim_run(pw, pt, pre);
        lemma_no_expose_run(pw, pt, pre);
        let a = tree_run(pre)->Ok_0;
        let d = drv_run(pw, pt, pre)->Ok_0;
        lemma_sim_step(pw, pt, a, d, evs.last());
    }
}

/// Theorem 4 (the same event, the same verdict). In a run where no pointer is exposed before
/// its last event:
/// - the tree semantics rejects the last event (it accepts the run without it, and rejects the
///   run) iff every watched monitor accepts the run without it and some watched monitor rejects
///   the run;
/// - if the tree rejects the last event as undefined behavior, some watched monitor does;
/// - if a watched monitor, for any choice, rejects the last event as undefined behavior, or as
///   unsupported, the tree rejects it the same way.
pub proof fn theorem_same_event(evs: Seq<TEv>)
    requires evs.len() > 0, no_expose(evs.drop_last()),
    ensures
        (tree_ok(evs.drop_last()) && !tree_ok(evs)) == (all_ok(evs.drop_last()) && !all_ok(evs)),
        tree_ok(evs.drop_last()) && tree_run(evs) is Ub ==> exists|w: nat, t: nat|
            #[trigger] drv_run(fixed(w), fixed(t), evs) is Ub,
        forall|pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool| tree_ok(evs.drop_last())
            && #[trigger] drv_run(pw, pt, evs) is Ub ==> tree_run(evs) is Ub,
        forall|pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool| tree_ok(evs.drop_last())
            && drv_ok(pw, pt, evs.drop_last()) && #[trigger] drv_run(pw, pt, evs) is Unsup
            ==> tree_run(evs) is Unsup,
{
    let pre = evs.drop_last();
    theorem_complete(pre);
    theorem_complete(evs);
    if tree_ok(pre) {
        assert forall|w: nat, t: nat| #[trigger] drv_ok(fixed(w), fixed(t), pre) by {
            if pre.len() > 0 {
                lemma_tree_prefix(pre);
                assert(no_expose(pre.drop_last())) by {
                    assert forall|i: int| 0 <= i < pre.drop_last().len() implies !(
                        #[trigger] pre.drop_last()[i] is Expose) by {
                        assert(pre.drop_last()[i] == pre[i]);
                    }
                }
                theorem_exact(fixed(w), fixed(t), pre);
            } else {
                lemma_rel_init(fixed(w), fixed(t));
            }
        }
        if tree_ok(evs) {
            assert forall|w: nat, t: nat| #[trigger] drv_ok(fixed(w), fixed(t), evs) by {
                theorem_exact(fixed(w), fixed(t), evs);
            }
        } else {
            lemma_fail(evs);
        }
        assert forall|pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool|
            #[trigger] drv_run(pw, pt, evs) is Ub implies tree_run(evs) is Ub by {
            lemma_sim_run(pw, pt, pre);
            let a = tree_run(pre)->Ok_0;
            if drv_run(pw, pt, pre) is Ok {
                let d = drv_run(pw, pt, pre)->Ok_0;
                lemma_sim_step(pw, pt, a, d, evs.last());
            }
        }
        assert forall|pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool|
            drv_ok(pw, pt, pre) && #[trigger] drv_run(pw, pt, evs) is Unsup implies tree_run(evs)
            is Unsup by {
            lemma_sim_run(pw, pt, pre);
            lemma_no_expose_run(pw, pt, pre);
            let a = tree_run(pre)->Ok_0;
            let d = drv_run(pw, pt, pre)->Ok_0;
            lemma_sim_step(pw, pt, a, d, evs.last());
        }
    }
}


// =============================================================================================
// Part 8. Kani's tree monitor implements the tree semantics of Part 1
// =============================================================================================
//
// `aliasing_monitor.rs` proves that each function of `kani_aliasing_monitor!` satisfies a
// relation on `AbsState` (`access_refines`, `wildcard_refines`, `retag_spec`,
// `end_protector_refines`, `dealloc_refines`, `expose_spec`). These lemmas show that whenever the
// tree monitor returns a decided result, it is the result of `tree_step`: the same next state
// (up to `node_eq`), or undefined behavior. The undecided results (`ACCESS_UNKNOWN_*`) fail as
// unsupported in Kani, and carry no claim.

/// The codes of undefined behavior.
pub open spec fn ub_code(c: u8) -> bool {
    c == ACCESS_INVALIDATED || c == ACCESS_WRITE_FROZEN || c == ACCESS_PROTECTOR
        || c == ACCESS_NOT_EXPOSED || c == ACCESS_PROTECTED_DEALLOC
}

pub proof fn lemma_same_state_sym(a: AbsState, b: AbsState)
    requires same_state(a, b),
    ensures same_state(b, a),
{
    assert forall|t: nat| t < b.count implies node_eq(#[trigger] a.nodes[t], b.nodes[t]) by {
        assert(node_eq(b.nodes[t], a.nodes[t]));
        assert(a.nodes[t].ancestors =~= b.nodes[t].ancestors);
    }
}

/// `apply_refines` is `tapply`.
pub proof fn bridge_apply(a: AbsState, b: AbsState, l: ISet<nat>, f: ISet<nat>, wr: bool, code: u8)
    requires apply_refines(a, b, l, f, wr, code),
    ensures
        code == ACCESS_OK ==> tapply(a, l, f, wr) is Some && same_state(tapply(a, l, f, wr)->Some_0, b),
        code != ACCESS_OK ==> tapply(a, l, f, wr) is None && ub_code(code),
{
    lemma_tapply(a, l, f, wr);
    if code == ACCESS_OK {
        let c = tapply(a, l, f, wr)->Some_0;
        assert forall|t: nat| t < c.count implies node_eq(#[trigger] b.nodes[t], c.nodes[t]) by {
            assert(apply_step(a, l, f, t, wr) is Some);
        }
    }
}

/// `monitor_access` (`access_refines`) through a tag.
pub proof fn bridge_access(a: AbsState, b: AbsState, tag: nat, wr: bool, code: u8)
    requires access_refines(a, b, tag, wr, code), tag < a.count,
    ensures
        code == ACCESS_OK ==> tree_access(a, TPtr::Tag(tag), wr) is Ok && same_state(tree_access(a,
            TPtr::Tag(tag), wr)->Ok_0, b),
        ub_code(code) ==> tree_access(a, TPtr::Tag(tag), wr) is Ub,
        code == ACCESS_UNKNOWN_EXPOSED ==> tree_access(a, TPtr::Tag(tag), wr) is Unsup,
{
    reveal(tree_wild);
    let x = eff(a, tag);
    if a.nodes[x].main {
        bridge_apply(a, b, local_set(a, x), foreign_set(a, x), wr, code);
    } else if !a.unknown_exposed {
        let r = lowest(a, x);
        let own = tree_set(a, r);
        let (wc, wl, wf) = wild_access(a, own, Some(r), wr);
        if wc == ACCESS_OK && code != ACCESS_UNKNOWN_WILDCARD {
            bridge_apply(a, b, local_set(a, x).union(wl), ISet::new(|t: nat| own.contains(t)
                && !a.nodes[x].ancestors.contains(t) && !a.nodes[t].cell).union(wf), wr, code);
        }
    }
}

/// `monitor_wildcard_access` (`wildcard_refines`): an access through a pointer created from an
/// integer.
pub proof fn bridge_wildcard(a: AbsState, b: AbsState, wr: bool, code: u8)
    requires wildcard_refines(a, b, wr, code),
    ensures
        code == ACCESS_OK ==> tree_access(a, TPtr::Int, wr) is Ok && same_state(tree_access(a,
            TPtr::Int, wr)->Ok_0, b),
        ub_code(code) ==> tree_access(a, TPtr::Int, wr) is Ub,
        code == ACCESS_UNKNOWN_EXPOSED ==> tree_access(a, TPtr::Int, wr) is Unsup,
{
    reveal(tree_wild);
    if !a.unknown_exposed {
        let (wc, wl, wf) = wild_access(a, ISet::empty(), None, wr);
        if wc == ACCESS_OK && code != ACCESS_UNKNOWN_WILDCARD {
            bridge_apply(a, b, wl, wf, wr, code);
        }
    }
}

/// `retag_node` is `new_node` for a parent that is a tag (not the sentinel `EXPOSED_TAG`).
pub proof fn bridge_retag_node(a: AbsState, q: nat, n: nat, g: Retag)
    requires q != EXPOSED_TAG as nat,
    ensures node_eq(retag_node(a, q, n, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong), new_node(a, Some(q), n, g)),
{
    assert(retag_node(a, q, n, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong).ancestors =~= new_node(a, Some(q), n, g).ancestors);
}

/// The same for a pointer created from an integer (`EXPOSED_TAG`), which starts a wildcard tree.
pub proof fn bridge_retag_node_int(a: AbsState, n: nat, g: Retag)
    requires !new_is_cell(g),
    ensures node_eq(retag_node(a, EXPOSED_TAG as nat, n, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, g.is_strong), new_node(a, None, n, g)),
{
    assert(retag_node(a, EXPOSED_TAG as nat, n, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, g.is_strong).ancestors =~= new_node(a, None, n, g).ancestors);
}

/// An access keeps the tags.
pub proof fn lemma_access_dom(a: AbsState, p: TPtr, wr: bool)
    requires ti(a), tree_access(a, p, wr) is Ok,
    ensures
        tree_access(a, p, wr)->Ok_0.count == a.count,
        forall|t: nat| t < a.count ==> #[trigger] tree_access(a, p, wr)->Ok_0.nodes.dom().contains(t),
{
    reveal(tree_wild);
    match p {
        TPtr::Tag(e) => {
            let x = eff(a, e);
            if a.nodes[x].main {
                lemma_tapply(a, local_set(a, x), foreign_set(a, x), wr);
            } else {
                let r = lowest(a, x);
                let own = tree_set(a, r);
                let (wc, wl, wf) = wild_access(a, own, Some(r), wr);
                lemma_tapply(a, local_set(a, x).union(wl), ISet::new(|t: nat| own.contains(t)
                    && !a.nodes[x].ancestors.contains(t) && !a.nodes[t].cell).union(wf), wr);
            }
        },
        TPtr::Int => {
            let (wc, wl, wf) = wild_access(a, ISet::empty(), None, wr);
            lemma_tapply(a, wl, wf, wr);
        },
        TPtr::Unknown => {},
    }
}

/// A new tag, from a state `m2` with the tags of `m`: `retag_spec`'s node is `new_node`'s.
pub proof fn bridge_new_tag(m: AbsState, m2: AbsState, b: AbsState, q: nat, g: Retag, r: nat)
    requires
        same_state(m2, m),
        forall|t: nat| t < m2.count ==> #[trigger] m2.nodes.dom().contains(t),
        q < m.count, q != EXPOSED_TAG as nat,
        retag_spec(m, b, q, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, g.is_strong,
            r, true),
        r != UNKNOWN_TAG as nat,
    ensures same_state(add_node(m2, new_node(m2, Some(q), m2.count, g)), b),
{
    let c = add_node(m2, new_node(m2, Some(q), m2.count, g));
    assert(r == m.count);
    assert forall|t: nat| t < c.count implies node_eq(#[trigger] b.nodes[t], c.nodes[t]) by {
        if t < m2.count {
            assert(node_eq(b.nodes[t], m.nodes[t]));
            assert(node_eq(m.nodes[t], m2.nodes[t]));
            assert(m2.nodes.dom().contains(t));
            assert(c.nodes[t] == m2.nodes[t]);
            assert(b.nodes[t].ancestors =~= c.nodes[t].ancestors);
        } else {
            assert(t == m2.count);
            bridge_retag_node(m, q, r, g);
            assert(node_eq(m.nodes[q], m2.nodes[q]));
            assert(new_node(m, Some(q), r, g).ancestors =~= new_node(m2, Some(q), r, g).ancestors);
            assert(eff(m, q) == eff(m2, q));
            assert(b.nodes[t].ancestors =~= c.nodes[t].ancestors);
        }
    }
}

pub proof fn lemma_ti_dom(a: AbsState)
    requires ti(a),
    ensures forall|t: nat| t < a.count ==> #[trigger] a.nodes.dom().contains(t),
{
    reveal(ti);
}

/// A retag: the read access the instrumentation emits first (`monitor_access` through the
/// parent, from `a` to `m`, when the new permission is initialized at the location), then
/// `monitor_new_borrow` (`retag_spec`, from `m` to `b`), which creates a tag (`r` is not the
/// unknown tag; the tree monitor gives up at 64 tags).
pub proof fn bridge_retag(a: AbsState, m: AbsState, b: AbsState, q: nat, g: Retag, c1: u8, r: nat)
    requires
        ti(a),
        q < a.count, q != EXPOSED_TAG as nat,
        g.covers && !new_is_cell(g) ==> access_refines(a, m, q, false, c1),
        !(g.covers && !new_is_cell(g)) ==> c1 == ACCESS_OK && same_state(a, m),
        c1 == ACCESS_OK ==> retag_spec(m, b, q, g.covers, g.in_cell, g.freeze, g.is_shared,
            g.is_protected, g.is_strong, r, true),
        c1 == ACCESS_OK ==> r != UNKNOWN_TAG as nat,
    ensures
        c1 == ACCESS_OK ==> tree_retag(a, TPtr::Tag(q), g) is Ok && same_state(tree_retag(a,
            TPtr::Tag(q), g)->Ok_0, b),
        ub_code(c1) ==> tree_retag(a, TPtr::Tag(q), g) is Ub,
{
    let reads = g.covers && !new_is_cell(g);
    if reads {
        bridge_access(a, m, q, false, c1);
    }
    if c1 == ACCESS_OK {
        let m2 = if reads { tree_access(a, TPtr::Tag(q), false)->Ok_0 } else { a };
        if reads {
            lemma_access_dom(a, TPtr::Tag(q), false);
        } else {
            lemma_ti_dom(a);
            lemma_same_state_sym(a, m);
        }
        assert(same_state(m2, m));
        assert(tree_retag(a, TPtr::Tag(q), g) == Out::Ok(add_node(m2, new_node(m2, Some(q),
            m2.count, g))));
        bridge_new_tag(m, m2, b, q, g, r);
    }
}


pub proof fn lemma_same_state_trans(a: AbsState, b: AbsState, c: AbsState)
    requires same_state(a, b), same_state(b, c),
    ensures same_state(a, c),
{
    assert forall|t: nat| t < a.count implies node_eq(#[trigger] c.nodes[t], a.nodes[t]) by {
        assert(node_eq(c.nodes[t], b.nodes[t]));
        assert(node_eq(b.nodes[t], a.nodes[t]));
        assert(c.nodes[t].ancestors =~= a.nodes[t].ancestors);
    }
}

/// `monitor_end_protector` (`end_protector_refines`, from `a` to `m`), then `monitor_return`
/// unprotects the tag. The result is `tree_end`'s, pointwise.
pub proof fn bridge_end(a: AbsState, m: AbsState, p: nat, code: u8)
    requires ti(a), p < a.count, end_protector_refines(a, m, p, code),
    ensures
        code == ACCESS_OK ==> tree_end(a, p) is Ok && tree_end(a, p)->Ok_0.count == m.count
            && tree_end(a, p)->Ok_0.unknown_exposed == m.unknown_exposed
            && forall|t: nat| t < m.count ==> node_eq(#[trigger] tree_end(a, p)->Ok_0.nodes[t],
                if t == p { unprotect(m.nodes[p]) } else { m.nodes[t] }),
        ub_code(code) ==> tree_end(a, p) is Ub,
        code == ACCESS_UNKNOWN_WILDCARD ==> tree_end(a, p) is Unsup,
{
    reveal(end_foreign);
    lemma_ti_dom(a);
    let n = a.nodes[p];
    if !end_cond(n) {
        let c = set_node(a, p, unprotect(n));
        assert forall|t: nat| t < m.count implies node_eq(#[trigger] c.nodes[t], if t == p {
            unprotect(m.nodes[p]) } else { m.nodes[t] }) by {
            assert(node_eq(m.nodes[t], a.nodes[t]));
            assert(c.nodes[t].ancestors =~= (if t == p { unprotect(m.nodes[p]) } else {
                m.nodes[t] }).ancestors);
        }
    } else if n.main {
        let l = local_set(a, p);
        let f = end_foreign(a, p);
        let k = n.perm == Perm::Active;
        assert(f =~= ISet::new(|t: nat| t < a.count && !a.nodes[p].ancestors.contains(t)
            && !desc_of(a, p, t) && !a.nodes[t].cell && !end_skipped(a, p, t)));
        bridge_apply(a, m, l, f, k, code);
        if code == ACCESS_OK {
            let b = tapply(a, l, f, k)->Some_0;
            lemma_tapply(a, l, f, k);
            let c = set_node(b, p, unprotect(b.nodes[p]));
            assert forall|t: nat| t < m.count implies node_eq(#[trigger] c.nodes[t], if t == p {
                unprotect(m.nodes[p]) } else { m.nodes[t] }) by {
                assert(node_eq(m.nodes[t], b.nodes[t]));
                assert(b.nodes.dom().contains(t));
                assert(c.nodes[t].ancestors =~= (if t == p { unprotect(m.nodes[p]) } else {
                    m.nodes[t] }).ancestors);
            }
        }
    }
}

/// `strong_ub` only depends on the nodes' flags.
pub proof fn lemma_strong_ub_same(a: AbsState, b: AbsState)
    requires same_state(a, b),
    ensures strong_ub(a) == strong_ub(b),
{
    if strong_ub(a) {
        let t = choose|t: nat| t < a.count && {
            let n = #[trigger] a.nodes[t];
            n.protected && n.strong && n.initialized && !n.cell
        };
        assert(node_eq(b.nodes[t], a.nodes[t]));
    }
    if strong_ub(b) {
        let t = choose|t: nat| t < b.count && {
            let n = #[trigger] b.nodes[t];
            n.protected && n.strong && n.initialized && !n.cell
        };
        assert(node_eq(b.nodes[t], a.nodes[t]));
    }
}

/// `monitor_dealloc` (`dealloc_refines`) through a tag.
pub proof fn bridge_dealloc(a: AbsState, b: AbsState, tag: nat, code: u8, ev: bool)
    requires dealloc_refines(a, b, tag, code, ev), tag < a.count, tag != EXPOSED_TAG as nat,
    ensures
        code == ACCESS_OK ==> tree_dealloc(a, TPtr::Tag(tag)) is Ok && same_state(tree_dealloc(a,
            TPtr::Tag(tag))->Ok_0, b),
        ub_code(code) ==> tree_dealloc(a, TPtr::Tag(tag)) is Ub,
        code == ACCESS_UNKNOWN_EXPOSED ==> tree_dealloc(a, TPtr::Tag(tag)) is Unsup,
{
    let (m, c1) = choose|m: AbsState, c1: u8| #[trigger] dealloc_witness(a, b, tag, code, m, c1, ev);
    assert(access_refines(a, m, tag, true, c1));
    bridge_access(a, m, tag, true, c1);
    if c1 == ACCESS_OK {
        let m2 = tree_access(a, TPtr::Tag(tag), true)->Ok_0;
        lemma_strong_ub_same(m2, m);
        lemma_same_state_trans(m2, m, b);
    }
}

/// `monitor_expose` (`expose_spec`) of a pointer tagged `tag`, which is a tag, or an unknown tag
/// (not the sentinel of pointers created from integers).
pub proof fn bridge_expose(a: AbsState, b: AbsState, tag: nat)
    requires ti(a), expose_spec(a, b, tag), tag != EXPOSED_TAG as nat,
    ensures tree_expose(a, TPtr::Tag(tag)) is Ok && same_state(tree_expose(a, TPtr::Tag(tag))->Ok_0, b),
{
    lemma_ti_dom(a);
    let c = tree_expose(a, TPtr::Tag(tag))->Ok_0;
    if tag < a.count {
        let x = tag;
        assert forall|t: nat| t < c.count implies node_eq(#[trigger] b.nodes[t], c.nodes[t]) by {
            if t != x {
                assert(node_eq(b.nodes[t], a.nodes[t]));
            }
            assert(b.nodes[t].ancestors =~= c.nodes[t].ancestors);
        }
    } else {
        assert forall|t: nat| t < c.count implies node_eq(#[trigger] b.nodes[t], c.nodes[t]) by {
            assert(node_eq(b.nodes[t], a.nodes[t]));
            assert(b.nodes[t].ancestors =~= c.nodes[t].ancestors);
        }
    }
}

/// A new tag from a pointer created from an integer: a wildcard tree.
pub proof fn bridge_new_tag_int(m: AbsState, m2: AbsState, b: AbsState, g: Retag, r: nat)
    requires
        same_state(m2, m),
        forall|t: nat| t < m2.count ==> #[trigger] m2.nodes.dom().contains(t),
        !new_is_cell(g),
        retag_spec(m, b, EXPOSED_TAG as nat, g.covers, g.in_cell, g.freeze, g.is_shared,
            g.is_protected, g.is_strong, r, true),
        r != UNKNOWN_TAG as nat,
    ensures same_state(add_node(m2, new_node(m2, None, m2.count, g)), b),
{
    let c = add_node(m2, new_node(m2, None, m2.count, g));
    assert(r == m.count);
    assert forall|t: nat| t < c.count implies node_eq(#[trigger] b.nodes[t], c.nodes[t]) by {
        if t < m2.count {
            assert(node_eq(b.nodes[t], m.nodes[t]));
            assert(node_eq(m.nodes[t], m2.nodes[t]));
            assert(m2.nodes.dom().contains(t));
            assert(c.nodes[t] == m2.nodes[t]);
            assert(b.nodes[t].ancestors =~= c.nodes[t].ancestors);
        } else {
            bridge_retag_node_int(m, r, g);
            assert(new_node(m, None, r, g).ancestors =~= new_node(m2, None, r, g).ancestors);
            assert(b.nodes[t].ancestors =~= c.nodes[t].ancestors);
        }
    }
}

/// A retag from a pointer created from an integer: the read is a wildcard access
/// (`wildcard_refines`), then `retag_spec` with the sentinel parent.
pub proof fn bridge_retag_int(a: AbsState, m: AbsState, b: AbsState, g: Retag, c1: u8, r: nat)
    requires
        ti(a),
        !new_is_cell(g),
        g.covers ==> wildcard_refines(a, m, false, c1),
        !g.covers ==> c1 == ACCESS_OK && same_state(a, m),
        c1 == ACCESS_OK ==> retag_spec(m, b, EXPOSED_TAG as nat, g.covers, g.in_cell, g.freeze,
            g.is_shared, g.is_protected, g.is_strong, r, true),
        c1 == ACCESS_OK ==> r != UNKNOWN_TAG as nat,
    ensures
        c1 == ACCESS_OK ==> tree_retag(a, TPtr::Int, g) is Ok && same_state(tree_retag(a,
            TPtr::Int, g)->Ok_0, b),
        ub_code(c1) ==> tree_retag(a, TPtr::Int, g) is Ub,
{
    if g.covers {
        bridge_wildcard(a, m, false, c1);
    }
    if c1 == ACCESS_OK {
        let m2 = if g.covers { tree_access(a, TPtr::Int, false)->Ok_0 } else { a };
        if g.covers {
            lemma_access_dom(a, TPtr::Int, false);
        } else {
            lemma_ti_dom(a);
            lemma_same_state_sym(a, m);
        }
        assert(same_state(m2, m));
        assert(tree_retag(a, TPtr::Int, g) == Out::Ok(add_node(m2, new_node(m2, None, m2.count,
            g))));
        bridge_new_tag_int(m, m2, b, g, r);
    }
}


/// `monitor_dealloc` through a pointer created from an integer: a wildcard write, then the
/// strong protector check.
pub proof fn bridge_dealloc_int(a: AbsState, b: AbsState, code: u8)
    requires dealloc_refines(a, b, EXPOSED_TAG as nat, code, true),
    ensures
        code == ACCESS_OK ==> tree_dealloc(a, TPtr::Int) is Ok && same_state(tree_dealloc(a,
            TPtr::Int)->Ok_0, b),
        ub_code(code) ==> tree_dealloc(a, TPtr::Int) is Ub,
        code == ACCESS_UNKNOWN_EXPOSED ==> tree_dealloc(a, TPtr::Int) is Unsup,
{
    let (m, c1) = choose|m: AbsState, c1: u8| #[trigger] dealloc_witness(a, b, EXPOSED_TAG as nat,
        code, m, c1, true);
    assert(wildcard_refines(a, m, true, c1));
    bridge_wildcard(a, m, true, c1);
    if c1 == ACCESS_OK {
        let m2 = tree_access(a, TPtr::Int, true)->Ok_0;
        lemma_strong_ub_same(m2, m);
        lemma_same_state_trans(m2, m, b);
    }
}

/// `monitor_expose` of a pointer created from an integer changes nothing.
pub proof fn bridge_expose_int(a: AbsState, b: AbsState)
    requires expose_spec(a, b, EXPOSED_TAG as nat), a.count <= 64,
    ensures tree_expose(a, TPtr::Int) is Ok && same_state(tree_expose(a, TPtr::Int)->Ok_0, b),
{
    assert forall|t: nat| t < a.count implies node_eq(#[trigger] b.nodes[t], a.nodes[t]) by {}
}

} // verus!

fn main() {}
