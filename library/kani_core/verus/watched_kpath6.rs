// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Several loops and nested loops with exposure slots: what a path of the check knows, the
//! exposures it sees, and the plan of heads the proof takes.
//!
//! A path of the check runs the events outside the iterations it skips. Which tags it knows
//! (those whose code is not the unknown tag) depends only on the heads it picks and on the
//! pointers it resets, not on its slots: a retag through a known pointer it does not reset adds
//! the new tag (`kn_ev`, `kn_run`), and a head keeps only the known tags older than the loop
//! (`kn_head`). So do the exposures it sees (`ckw`): of a tag it knows, through a pointer it does
//! not reset, in the parts it runs. The plan (`cplan`) makes theorem 25's choice at each loop
//! execution from the `k = 0` instance and that knowledge alone: the head of the goal's
//! iteration if every head before it passes the head's conditions (`cgood_k`: the latch check,
//! the `usable` clauses, and no slot dead at the entry come back), else the iteration before the
//! first head that fails them, whose latch check or revived slot becomes the goal.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{WatchedSlot, slot_empty_fn, WATCHED_OK, WATCHED_UNKNOWN_TAG};
use crate::watched_compose::{no_int, no_int_ev};
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kloop::*;
use crate::watched_kcontract::*;
use crate::watched_kcontractr::*;
use crate::watched_kcontract6r::{kusable_ok, klatch_wt};
use crate::watched_kframes::lemma_run_step;
use crate::watched_kwild::*;
use crate::watched_kloopsr::{CCtx, CGoal, cin, cend_of, lx_ok};

verus! {

// =============================================================================================
// What a path knows
// =============================================================================================

/// The tree's number of tags before event `t`.
pub open spec fn tcount(evs: Seq<TEv>, t: nat) -> nat {
    tree_run(evs.take(t as int))->Ok_0.count
}

/// What the check knows after an event whose new tag, if any, is `n`: the new tag of a retag
/// through a known pointer it does not reset.
pub open spec fn kn_ev(kn: spec_fn(nat) -> bool, ev: TEv, rs: bool, n: nat) -> spec_fn(nat) -> bool {
    match ev {
        TEv::Retag(TPtr::Tag(q), _) => if q < n && kn(q) && !rs {
            |x: nat| kn(x) || x == n
        } else {
            kn
        },
        _ => kn,
    }
}

/// What the check knows after the events `p..t`, with the resets `rho`.
pub open spec fn kn_run(evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat, t: nat,
    kn: spec_fn(nat) -> bool) -> spec_fn(nat) -> bool
    decreases t - p,
{
    if t <= p {
        kn
    } else {
        let u = (t - 1) as nat;
        kn_ev(kn_run(evs, rho, p, u, kn), evs[u as int], rho(u), tcount(evs, u))
    }
}

/// What the check knows at a head of a loop whose entry had `nb` tags.
pub open spec fn kn_head(kn: spec_fn(nat) -> bool, nb: nat) -> spec_fn(nat) -> bool {
    |x: nat| x < nb && kn(x)
}

/// The knowledge of the check's state `d`.
pub open spec fn ckn(d: XDrv, x: nat) -> bool {
    x < d.tags.len() && d.tags[x as int] != WATCHED_UNKNOWN_TAG
}

pub proof fn lemma_kn_run_step(evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat, t: nat,
    kn: spec_fn(nat) -> bool)
    requires
        p <= t,
    ensures
        kn_run(evs, rho, p, t + 1, kn) == kn_ev(kn_run(evs, rho, p, t, kn), evs[t as int], rho(t),
            tcount(evs, t)),
{
}

/// The knowledge of the start of a segment is kept along it.
pub proof fn lemma_kn_run_keep(evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat, t: nat,
    kn: spec_fn(nat) -> bool, x: nat)
    requires
        kn(x),
    ensures
        kn_run(evs, rho, p, t, kn)(x),
    decreases t - p,
{
    if t > p {
        lemma_kn_run_keep(evs, rho, p, (t - 1) as nat, kn, x);
    }
}

/// A tag the check knows after `p..t` it knew at `p`, or the segment created it.
pub proof fn lemma_kn_run_old(evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat, t: nat,
    kn: spec_fn(nat) -> bool, x: nat)
    requires
        p <= t <= evs.len(),
        tree_ok(evs.take(t as int)),
        kn_run(evs, rho, p, t, kn)(x),
    ensures
        kn(x) || tcount(evs, p) <= x,
    decreases t - p,
{
    if t > p {
        let u = (t - 1) as nat;
        lemma_tree_take_ok(evs, u as int, t as int);
        let ku = kn_run(evs, rho, p, u, kn);
        if ku(x) {
            lemma_kn_run_old(evs, rho, p, u, kn, x);
        } else {
            assert(x == tcount(evs, u));
            lemma_count_grows(evs, p as int, u as int);
        }
    }
}

/// The knowledge of a segment, split at `s`.
pub proof fn lemma_kn_run_split(evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat, s: nat, t: nat,
    kn: spec_fn(nat) -> bool)
    requires
        p <= s <= t,
    ensures
        kn_run(evs, rho, p, t, kn) == kn_run(evs, rho, s, t, kn_run(evs, rho, p, s, kn)),
    decreases t - s,
{
    if t > s {
        lemma_kn_run_split(evs, rho, p, s, (t - 1) as nat, kn);
    }
}

/// A retag through a tag of the tree adds a tag.
pub proof fn lemma_retag_adds(evs: Seq<TEv>, q: nat)
    requires
        q < evs.len(),
        tree_ok(evs.take(q as int + 1)),
        evs[q as int] is Retag,
        evs[q as int]->Retag_0 is Tag,
        evs[q as int]->Retag_0->Tag_0 < tcount(evs, q),
    ensures
        tcount(evs, q + 1) == tcount(evs, q) + 1,
{
    lemma_run_step(evs, q as int);
    let a = tree_run(evs.take(q as int))->Ok_0;
    let p = evs[q as int]->Retag_0;
    let g = evs[q as int]->Retag_1;
    let b = if g.covers && !new_is_cell(g) {
        tree_access(a, p, false)->Ok_0
    } else {
        a
    };
    lemma_cread_tree(a, b, p, g);
}

/// What a segment knows is of tags that exist.
pub proof fn lemma_kn_run_lt(evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat, t: nat,
    kn: spec_fn(nat) -> bool, x: nat)
    requires
        p <= t <= evs.len(),
        tree_ok(evs.take(t as int)),
        forall|y: nat| #[trigger] kn(y) ==> y < tcount(evs, p),
        kn_run(evs, rho, p, t, kn)(x),
    ensures
        x < tcount(evs, t),
    decreases t - p,
{
    if t > p {
        let u = (t - 1) as nat;
        lemma_tree_take_ok(evs, u as int, t as int);
        let ku = kn_run(evs, rho, p, u, kn);
        if ku(x) {
            lemma_kn_run_lt(evs, rho, p, u, kn, x);
            lemma_count_grows(evs, u as int, t as int);
        } else {
            assert(x == tcount(evs, u));
            lemma_retag_adds(evs, u);
        }
    }
}

// =============================================================================================
// The head's conditions from the `k = 0` instance and the knowledge
// =============================================================================================

/// Slot `j` of the instance's state `d` holds a tag the check knows (`kn`).
pub open spec fn cknowsj(kn: spec_fn(nat) -> bool, d: XDrv, j: int) -> bool {
    kslot(d.s, j).chosen && kn(d.hold[j])
}

/// The instance's state `d` at a loop's entry as the check's snapshot has it: `W` and `T` if the
/// check knows their tags, the other slots free.
pub open spec fn cproj(d: XDrv, kn: spec_fn(nat) -> bool) -> KState {
    KState {
        w: if cknowsj(kn, d, 0) {
            d.s.w
        } else {
            slot_empty_fn()
        },
        t: if cknowsj(kn, d, 1) {
            d.s.t
        } else {
            slot_empty_fn()
        },
        e1: slot_empty_fn(),
        e2: slot_empty_fn(),
        e3: slot_empty_fn(),
        e4: slot_empty_fn(),
        ..d.s
    }
}

/// The instance's codes as the check knows them.
pub open spec fn cprojt(d: XDrv, kn: spec_fn(nat) -> bool) -> Seq<u8> {
    Seq::new(
        d.tags.len(),
        |q: int|
            if kn(q as nat) {
                d.tags[q]
            } else {
                WATCHED_UNKNOWN_TAG
            },
    )
}

/// No slot of the instance dead at the entry `b` (filled with a tag the check does not know) is
/// protected and initialized at `l`.
pub open spec fn cnorev_k(tr: Seq<XDrv>, kn: spec_fn(nat) -> bool, b: nat, l: nat) -> bool {
    forall|j: int|
        0 <= j < 2 && #[trigger] kslot(tr[b as int].s, j).chosen && !kn(tr[b as int].hold[j])
            ==> !kslot(tr[l as int].s, j).protected || !kslot(tr[l as int].s, j).initialized
}

/// The latch check and the `usable` clauses `us` of the instance at head `f` of a loop
/// execution with heads `ls` and entry `b`, against the snapshot the check has.
pub open spec fn clatch_k(tr: Seq<XDrv>, ls: Seq<nat>, kn: spec_fn(nat) -> bool, b: nat,
    r: (u8, u8, u8, u8), us: Seq<(nat, bool)>, f: int) -> bool {
    let e = cproj(tr[b as int], kn);
    let x = tr[ls[f] as int].s;
    klatch_wt(x, e, r.0, r.1, r.2, r.3) && kusable_ok(x, e, cprojt(tr[b as int], kn), us)
}

/// The head's conditions at head `hh`.
pub open spec fn cgood_k(tr: Seq<XDrv>, ls: Seq<nat>, kn: spec_fn(nat) -> bool, b: nat,
    r: (u8, u8, u8, u8), us: Seq<(nat, bool)>, hh: int) -> bool {
    clatch_k(tr, ls, kn, b, r, us, hh) && cnorev_k(tr, kn, b, ls[hh])
}

/// The first head among `h..=ht` that fails the head's conditions, if any.
pub open spec fn cfirst_bad(tr: Seq<XDrv>, ls: Seq<nat>, kn: spec_fn(nat) -> bool, b: nat,
    r: (u8, u8, u8, u8), us: Seq<(nat, bool)>, h: int, ht: int) -> Option<int>
    decreases ht + 1 - h,
{
    if h > ht || h < 1 {
        None
    } else if !cgood_k(tr, ls, kn, b, r, us, h) {
        Some(h)
    } else {
        cfirst_bad(tr, ls, kn, b, r, us, h + 1, ht)
    }
}

/// The head of the iteration that holds `pos`, from `h` on (the last head if `pos` is after it).
pub open spec fn cfind(ls: Seq<nat>, pos: nat, h: int) -> int
    decreases ls.len() - h,
{
    if h < 0 || h + 1 >= ls.len() || pos < ls[h + 1] {
        h
    } else {
        cfind(ls, pos, h + 1)
    }
}

/// Event `pos` is the first initialization of tag `t`.
pub open spec fn cinit_at(evs: Seq<TEv>, t: nat, pos: int) -> bool {
    &&& tree_ok(evs.take(pos + 1))
    &&& t < tree_run(evs.take(pos))->Ok_0.count
    &&& !tree_run(evs.take(pos))->Ok_0.nodes[t].initialized
    &&& tree_run(evs.take(pos + 1))->Ok_0.nodes[t].initialized
}

/// The first initialization of `t` in `l..lf`.
pub open spec fn crev_pos(evs: Seq<TEv>, l: nat, lf: nat, t: nat) -> nat {
    choose|pos: nat| l <= pos < lf && cinit_at(evs, t, pos as int)
}

/// The slot dead at the entry `b` that is protected and initialized at `lf`.
pub open spec fn crev_slot(tr: Seq<XDrv>, kn: spec_fn(nat) -> bool, b: nat, lf: nat) -> int {
    if kslot(tr[b as int].s, 0).chosen && !kn(tr[b as int].hold[0]) && kslot(tr[lf as int].s,
        0).protected && kslot(tr[lf as int].s, 0).initialized {
        0
    } else {
        1
    }
}

/// The goal of the iteration before the first head `f` that fails the head's conditions: its
/// latch check, or the first initialization of the tag of the slot that came back.
pub open spec fn cgoal_bad(evs: Seq<TEv>, tr: Seq<XDrv>, ls: Seq<nat>, kn: spec_fn(nat) -> bool,
    b: nat, r: (u8, u8, u8, u8), us: Seq<(nat, bool)>, f: int) -> CGoal {
    if !clatch_k(tr, ls, kn, b, r, us, f) {
        CGoal { kind: 1u8, pos: ls[f], t: 0 }
    } else {
        let t = tr[b as int].hold[crev_slot(tr, kn, b, ls[f])];
        CGoal { kind: 2u8, pos: crev_pos(evs, ls[f - 1], ls[f], t), t }
    }
}

// =============================================================================================
// The plan and the exposures a path sees
// =============================================================================================

/// The plan from loop execution `i` on, for a path at `p` in context `c` knowing `kn`, with goal
/// `g` (theorem 25's choice, from the `k = 0` instance `tr`).
pub open spec fn cplan(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, c: CCtx, i: nat, p: nat, kn: spec_fn(nat) -> bool, g: CGoal)
    -> spec_fn(nat) -> int
    decreases lx.len() - i,
{
    if i >= lx.len() {
        |x: nat| 0int
    } else if !cin(lp, i as int, c) {
        cplan(evs, tr, lx, lp, rts, us, rho, c, (i + 1) as nat, p, kn, g)
    } else {
        let ls = lx[i as int];
        let b = ls[0];
        if g.pos < b {
            |x: nat| 0int
        } else {
            let knb = kn_run(evs, rho, p, b, kn);
            let r = rts(i);
            let ht = cfind(ls, g.pos, 0);
            let fo = cfirst_bad(tr, ls, knb, b, r, us(i), 1, ht);
            let h = match fo {
                Some(f) => f - 1,
                None => ht,
            };
            let g2 = match fo {
                Some(f) => cgoal_bad(evs, tr, ls, knb, b, r, us(i), f),
                None => g,
            };
            let c2 = if h + 1 < ls.len() {
                CCtx { id: i as int, it: h, snap: c.snap }
            } else {
                c
            };
            let sub = cplan(evs, tr, lx, lp, rts, us, rho, c2, (i + 1) as nat, ls[h], kn_head(knb,
                tcount(evs, b)), g2);
            |x: nat| if x == i { h } else { sub(x) }
        }
    }
}

/// The check sees the exposure at `t`: of a tag it knows, through a pointer it does not reset.
pub open spec fn cvis(evs: Seq<TEv>, rho: spec_fn(nat) -> bool, kn: spec_fn(nat) -> bool, t: nat)
    -> bool {
    &&& evs[t as int] is Expose
    &&& evs[t as int]->Expose_0 is Tag
    &&& kn(evs[t as int]->Expose_0->Tag_0)
    &&& !rho(t)
}

/// The path of the plan `plan` from `p` in context `c`, before loop execution `i`, knowing `kn`,
/// runs event `t` and sees its exposure.
pub open spec fn ckw(evs: Seq<TEv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rho: spec_fn(nat) -> bool, plan: spec_fn(nat) -> int, c: CCtx, i: nat, p: nat,
    kn: spec_fn(nat) -> bool, t: nat) -> bool
    decreases lx.len() - i,
{
    if i >= lx.len() {
        p <= t < cend_of(evs, lx, c) && cvis(evs, rho, kn_run(evs, rho, p, t, kn), t)
    } else if !cin(lp, i as int, c) {
        ckw(evs, lx, lp, rho, plan, c, (i + 1) as nat, p, kn, t)
    } else {
        let ls = lx[i as int];
        let b = ls[0];
        let h = plan(i);
        ||| p <= t < b && cvis(evs, rho, kn_run(evs, rho, p, t, kn), t)
        ||| p <= b && 0 <= h < ls.len() && b <= ls[h] && ls[h] <= t && {
            let knh = kn_head(kn_run(evs, rho, p, b, kn), tcount(evs, b));
            if h + 1 < ls.len() {
                ckw(evs, lx, lp, rho, plan, CCtx { id: i as int, it: h, snap: c.snap }, (i + 1) as nat,
                    ls[h], knh, t)
            } else {
                ckw(evs, lx, lp, rho, plan, c, (i + 1) as nat, ls[h], knh, t)
            }
        }
    }
}

/// An exposure a path sees is of a tag it knew at its start, or one created since.
pub proof fn lemma_ckw_known(evs: Seq<TEv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rho: spec_fn(nat) -> bool, plan: spec_fn(nat) -> int, c: CCtx, i: nat, p: nat,
    kn: spec_fn(nat) -> bool, t: nat)
    requires
        ckw(evs, lx, lp, rho, plan, c, i, p, kn, t),
        t <= evs.len(),
        tree_ok(evs.take(t as int)),
    ensures
        p <= t,
        evs[t as int] is Expose && evs[t as int]->Expose_0 is Tag,
        kn(evs[t as int]->Expose_0->Tag_0) || tcount(evs, p) <= evs[t as int]->Expose_0->Tag_0,
    decreases lx.len() - i,
{
    let u = evs[t as int]->Expose_0->Tag_0;
    if i >= lx.len() {
        lemma_kn_run_old(evs, rho, p, t, kn, u);
    } else if !cin(lp, i as int, c) {
        lemma_ckw_known(evs, lx, lp, rho, plan, c, (i + 1) as nat, p, kn, t);
    } else {
        let ls = lx[i as int];
        let b = ls[0];
        let h = plan(i);
        if p <= t < b && cvis(evs, rho, kn_run(evs, rho, p, t, kn), t) {
            lemma_kn_run_old(evs, rho, p, t, kn, u);
        } else {
            let knb = kn_run(evs, rho, p, b, kn);
            let knh = kn_head(knb, tcount(evs, b));
            let l = ls[h];
            if h + 1 < ls.len() {
                lemma_ckw_known(evs, lx, lp, rho, plan, CCtx { id: i as int, it: h, snap: c.snap },
                    (i + 1) as nat, l, knh, t);
            } else {
                lemma_ckw_known(evs, lx, lp, rho, plan, c, (i + 1) as nat, l, knh, t);
            }
            lemma_tree_take_ok(evs, b as int, t as int);
            lemma_tree_take_ok(evs, l as int, t as int);
            if knh(u) {
                lemma_kn_run_old(evs, rho, p, b, kn, u);
            } else {
                lemma_count_grows(evs, p as int, l as int);
            }
        }
    }
}

} // verus!
