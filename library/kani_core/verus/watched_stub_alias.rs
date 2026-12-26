// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! `kani::alias` predicates in loop invariants. The checks evaluate each predicate the invariant
//! uses as a clause: where the loop starts and where each iteration ends they check it (a decided
//! false clause fails, an undecided one fails as unsupported), and at the head, after the havoc,
//! they assume the decided ones. The head's assumption must not exclude the state that stands for
//! the real run: the head's view of the real state (`head_view`, one of the head's choices). Each
//! predicate reads, at the tracked byte, the slots above a pointer and whether they are filled and
//! damaged (`usable_rd`, `usable_wr`, `on_path`, `above`), or whether its tag is known (`known`,
//! never assumed). The head's view has the real slots, or the real ones without a `T` an
//! iteration filled, and each pointer's real bits, those bits without `T`'s, or the unknown tag.
//! Every predicate is a statement about all filled slots above a pointer, so it holds of fewer
//! slots where it holds of more, and a pointer the head forgets leaves it undecided. So where the
//! real state's clause holds (the latch checked it), the head's view's holds or is undecided,
//! which fails closed: the assumption never prunes the real run (`theorem_alias_head`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub_rec::{head_view, drop_t_p};
use crate::watched_stub::lemma_get_ok;

verus! {

/// A predicate's value at the tracked byte: decided, or undecided (an unknown tag).
pub enum Dec {
    Yes,
    No,
    Undecided,
}

pub open spec fn dec(b: bool) -> Dec {
    if b {
        Dec::Yes
    } else {
        Dec::No
    }
}

/// A slot that is filled and above the pointer lets it read (not Disabled), or write (not
/// Disabled, not Frozen, not a protected conflicted Reserved).
pub open spec fn slot_usable(n: Option<WNode>, wr: bool) -> bool {
    match n {
        Some(x) => {
            &&& x.perm != Perm::Disabled
            &&& wr ==> x.perm != Perm::Frozen
            &&& wr ==> !(x.protected && (x.perm matches Perm::Reserved { conflicted: true, .. }))
        },
        None => true,
    }
}

/// `usable_rd(p)` (`wr` false) and `usable_wr(p)` (`wr` true): every filled slot above `p` lets it
/// read, or write.
pub open spec fn usable(m: SMon, p: SPtr, wr: bool) -> Dec {
    match p {
        SPtr::Unknown => Dec::Undecided,
        SPtr::Tag { w, t, .. } => dec((w ==> slot_usable(m.w, wr)) && (t ==> slot_usable(m.t, wr))),
    }
}

/// `on_path(p)`: every filled slot that is not Disabled is above `p`.
pub open spec fn on_path(m: SMon, p: SPtr) -> Dec {
    match p {
        SPtr::Unknown => Dec::Undecided,
        SPtr::Tag { w, t, .. } => dec(
            (m.w is Some && m.w->Some_0.perm != Perm::Disabled ==> w) && (m.t is Some
                && m.t->Some_0.perm != Perm::Disabled ==> t),
        ),
    }
}

/// `above(p, q)`: the filled slots above `p` are above `q`.
pub open spec fn above(p: SPtr, q: SPtr) -> Dec {
    match (p, q) {
        (SPtr::Tag { w: pw, t: pt, .. }, SPtr::Tag { w: qw, t: qt, .. }) => dec(
            (pw ==> qw) && (pt ==> qt),
        ),
        _ => Dec::Undecided,
    }
}

/// A clause the head assumes: a predicate on variables of the state.
pub enum Clause {
    Usable { v: nat, wr: bool },
    OnPath { v: nat },
    Above { v: nat, u: nat },
}

pub open spec fn clause(c: Cfg, cl: Clause) -> Dec {
    match cl {
        Clause::Usable { v, wr } => usable(c.m, get(c.env, v), wr),
        Clause::OnPath { v } => on_path(c.m, get(c.env, v)),
        Clause::Above { v, u } => above(get(c.env, v), get(c.env, u)),
    }
}

/// The head's view of the real state: the real slots and pointers (each, or unknown), or the real
/// slots without `T` and the pointers without `T`'s bits (each, or unknown).
pub open spec fn view_ok(c: Cfg, h: Cfg) -> bool {
    ||| (h.m == c.m && forall|x: nat| #[trigger] get(h.env, x) == get(c.env, x) || get(h.env, x)
        is Unknown)
    ||| (h.m == (SMon { t: None, tw: false, wt: false, ..c.m }) && forall|x: nat|
        #[trigger] get(h.env, x) == drop_t_p(get(c.env, x)) || get(h.env, x) is Unknown)
}

/// `head_view` is such a view: a carried pointer keeps its tag (without `T`'s bits where `T` was
/// free at entry), another keeps the entry's where it still has it, which, where `T` was free at
/// entry, has no `T` bit.
proof fn lemma_head_view_ok(ce: Cfg, c: Cfg, cr: ISet<nat>)
    requires
        cinv(ce),
        cinv(c),
    ensures
        view_ok(c, head_view(ce, c, cr)),
{
    let h = head_view(ce, c, cr);
    if ce.m.t is Some {
        assert(h.m == c.m);
        assert forall|x: nat| #[trigger] get(h.env, x) == get(c.env, x) || get(h.env, x) is Unknown by {
            if h.env.dom().contains(x) && !cr.contains(x) && get(c.env, x) == get(ce.env, x) {
                assert(get(h.env, x) == get(ce.env, x));
            }
        }
    } else if c.m.t is None {
        assert(h.m == c.m);
        assert forall|x: nat| #[trigger] get(h.env, x) == get(c.env, x) || get(h.env, x) is Unknown by {
            lemma_get_ok(c.m, c.env, x);
            if h.env.dom().contains(x) && !cr.contains(x) && get(c.env, x) == get(ce.env, x) {
                assert(get(h.env, x) == get(ce.env, x));
            }
        }
    } else {
        assert(h.m == (SMon { t: None, tw: false, wt: false, ..c.m }));
        assert forall|x: nat| #[trigger] get(h.env, x) == drop_t_p(get(c.env, x)) || get(h.env, x)
            is Unknown by {
            lemma_get_ok(ce.m, ce.env, x);
            if h.env.dom().contains(x) && !cr.contains(x) && get(c.env, x) == get(ce.env, x) {
                assert(get(h.env, x) == get(ce.env, x));
            }
        }
    }
}

/// One clause: where it holds of the real state, it holds of a view of it or is undecided.
proof fn lemma_clause_view(c: Cfg, h: Cfg, cl: Clause)
    requires
        cinv(c),
        view_ok(c, h),
        clause(c, cl) == Dec::Yes,
    ensures
        clause(h, cl) != Dec::No,
{
    match cl {
        Clause::Usable { v, wr } => {
            assert(get(h.env, v) == get(c.env, v) || get(h.env, v) == drop_t_p(get(c.env, v)) || get(
                h.env,
                v,
            ) is Unknown);
        },
        Clause::OnPath { v } => {
            assert(get(h.env, v) == get(c.env, v) || get(h.env, v) == drop_t_p(get(c.env, v)) || get(
                h.env,
                v,
            ) is Unknown);
        },
        Clause::Above { v, u } => {
            assert(get(h.env, v) == get(c.env, v) || get(h.env, v) == drop_t_p(get(c.env, v)) || get(
                h.env,
                v,
            ) is Unknown);
            assert(get(h.env, u) == get(c.env, u) || get(h.env, u) == drop_t_p(get(c.env, u)) || get(
                h.env,
                u,
            ) is Unknown);
        },
    }
}

/// **The head's assumption keeps the real run.** At a loop head, let `c` be the real state (the
/// real iterations' end) and `ce` the state where the loop started, in which no pointer has `T`'s
/// bit where `T` was free. For every clause that the real state meets (the latch checked it), the
/// head's view of the real state meets it or leaves it undecided, which fails as unsupported:
/// the head's assumption of the decided clauses never prunes the head's view of the real state.
pub proof fn theorem_alias_head(ce: Cfg, c: Cfg, cr: ISet<nat>, cls: Seq<Clause>)
    requires
        cinv(ce),
        cinv(c),
        forall|j: int| 0 <= j < cls.len() ==> #[trigger] clause(c, cls[j]) == Dec::Yes,
    ensures
        forall|j: int| 0 <= j < cls.len() ==> #[trigger] clause(head_view(ce, c, cr), cls[j])
            != Dec::No,
{
    let h = head_view(ce, c, cr);
    lemma_head_view_ok(ce, c, cr);
    assert forall|j: int| 0 <= j < cls.len() implies #[trigger] clause(h, cls[j]) != Dec::No by {
        lemma_clause_view(c, h, cls[j]);
    }
}

} // verus!
