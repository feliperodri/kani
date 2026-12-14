// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Part D of the watched-tag monitor's proof: facts about the tree semantics that the
//! watched-tag monitor's handling of pointers created from integers relies on.
//!
//! - `lemma_ti_run`: the tree semantics' invariants `ti` hold on every run it accepts, wildcard
//!   accesses included.
//! - `theorem_facts`: on every run the tree accepts, for two tags of the allocation's own tree
//!   that are not related (neither is an ancestor of the other):
//!   - fact 1: if one is protected and initialized, the other is not Active;
//!   - fact 2: if one is protected and Active, the other is not initialized, unless it is
//!     Disabled or an interior-mutable Reserved.
//!
//!   So the protector end access of a tag no slot follows changes an unrelated tag of the
//!   allocation's tree only by disabling it while it is not initialized, or, for a read end,
//!   by making it conflicted while it is protected and Reserved (`lemma_skipped_end`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_compose::{drv_new, lemma_drv_retag};

verus! {

// =============================================================================================
// Part D. Facts of the tree semantics
// =============================================================================================

// ---------------------------------------------------------------------------------------------
// The invariants on every accepted run, wildcard accesses included
// ---------------------------------------------------------------------------------------------

/// The sets of a wildcard access that keeps the tree's invariants: the local tags are closed
/// under ancestors, and the foreign ones under descendants (`lemma_tapply_ti`'s premise).
pub open spec fn closed_sets(a: AbsState, l: ISet<nat>, f: ISet<nat>) -> bool {
    forall|p: nat, x: nat|
        #![trigger a.nodes[p].ancestors.contains(x), l.contains(p)]
        #![trigger a.nodes[p].ancestors.contains(x), f.contains(x)]
        p < a.count && a.nodes[p].ancestors.contains(x) && x != p && a.nodes[p].protected
            && !a.nodes[x].cell ==> (l.contains(p) ==> l.contains(x)) && (f.contains(x)
            ==> l.contains(p) || f.contains(p))
}

/// The local tags of a wildcard access that does not fail are the ancestors of a main
/// candidate, closed under ancestors; its foreign tags are closed under descendants.
pub proof fn lemma_wild_closed(a: AbsState, own: ISet<nat>, root: Option<nat>, wr: bool)
    requires
        ti(a),
        !wild_ub(a, own, root, wr),
        forall|t: nat, u: nat|
            #![trigger own.contains(t), a.nodes[t].ancestors.contains(u)]
            t < a.count && a.nodes[t].ancestors.contains(u) ==> (own.contains(t) == own.contains(
                u)),
    ensures
        ({
            let (wc, wl, wf) = wild_access(a, own, root, wr);
            closed_sets(a, wl, wf)
        }),
{
    reveal(ti);
    let (wc, wl, wf) = wild_access(a, own, root, wr);
    assert forall|p: nat, x: nat|
        #![trigger a.nodes[p].ancestors.contains(x), wl.contains(p)]
        #![trigger a.nodes[p].ancestors.contains(x), wf.contains(x)]
        p < a.count && a.nodes[p].ancestors.contains(x) && x != p && a.nodes[p].protected
            && !a.nodes[x].cell implies (wl.contains(p) ==> wl.contains(x)) && (wf.contains(x)
        ==> wl.contains(p) || wf.contains(p)) by {
        assert(node_ok(a.nodes[p]));
        assert(x <= p && a.nodes[x].main == a.nodes[p].main);
        if wl.contains(p) {
            assert forall|c: nat| #[trigger] wmain_cand(a, own, c, wr) implies a.nodes[
                c].ancestors.contains(x) by {
                assert(a.nodes[c].ancestors.contains(p));
            }
        }
        if wf.contains(x) && !wl.contains(p) {
            assert(!own.contains(p));
            if wany(a, own, p, wr) {
                let c = choose|c: nat| #[trigger] wcand(a, own, c, wr) && a.nodes[
                    c].ancestors.contains(p);
                assert(a.nodes[c].ancestors.contains(x));
                assert(wany(a, own, x, wr));
            }
        }
    }
}

/// A non-empty set of naturals has a smallest element.
pub proof fn lemma_min_exists(s: ISet<nat>, k: nat)
    requires
        s.contains(k),
    ensures
        exists|m: nat| s.contains(m) && forall|u: nat| #[trigger] s.contains(u) ==> m <= u,
    decreases k,
{
    if exists|j: nat| j < k && s.contains(j) {
        let j = choose|j: nat| j < k && s.contains(j);
        lemma_min_exists(s, j);
    } else {
        assert forall|u: nat| #[trigger] s.contains(u) implies k <= u by {
            if u < k {
                assert(u < k && s.contains(u));
            }
        }
    }
}

/// `lowest(a, x)` is the root of `x`'s tree: an ancestor of `x` with no ancestor but itself.
pub proof fn lemma_lowest(a: AbsState, x: nat)
    requires
        ti(a),
        x < a.count,
    ensures
        a.nodes[x].ancestors.contains(lowest(a, x)),
        forall|u: nat| #[trigger] a.nodes[x].ancestors.contains(u) ==> lowest(a, x) <= u,
        lowest(a, x) <= x,
        forall|u: nat| #[trigger] a.nodes[lowest(a, x)].ancestors.contains(u) ==> u == lowest(a, x),
{
    reveal(ti);
    lemma_min_exists(a.nodes[x].ancestors, x);
    let r = lowest(a, x);
    assert forall|u: nat| #[trigger] a.nodes[r].ancestors.contains(u) implies u == r by {
        assert(a.nodes[x].ancestors.contains(u));
        assert(u <= r);
    }
}

/// The source tree of a wildcard access from a tag `x` of a wildcard tree: a tag is in it iff its
/// ancestors are.
pub proof fn lemma_own_closed(a: AbsState, x: nat)
    requires
        ti(a),
        x < a.count,
    ensures
        ({
            let own = tree_set(a, lowest(a, x));
            forall|t: nat, u: nat|
                #![trigger own.contains(t), a.nodes[t].ancestors.contains(u)]
                t < a.count && a.nodes[t].ancestors.contains(u) ==> (own.contains(t)
                    == own.contains(u))
        }),
{
    reveal(ti);
    lemma_lowest(a, x);
    let r = lowest(a, x);
    let own = tree_set(a, r);
    assert forall|t: nat, u: nat|
        #![trigger own.contains(t), a.nodes[t].ancestors.contains(u)]
        t < a.count && a.nodes[t].ancestors.contains(u) implies (own.contains(t) == own.contains(
        u)) by {
        assert(u <= t);
        if own.contains(u) {
            assert(a.nodes[u].ancestors.contains(r));
            assert(a.nodes[t].ancestors.contains(r));
        }
        if own.contains(t) {
            assert(a.nodes[t].ancestors.contains(r));
            if r <= u {
                assert(a.nodes[u].ancestors.contains(r));
            } else {
                assert(a.nodes[r].ancestors.contains(u));
            }
        }
    }
}

/// The sets of a wildcard access from a tag `x` of a wildcard tree: its own tree sees an ordinary
/// access, the others the wildcard access.
pub open spec fn wild_src_sets(a: AbsState, x: nat, wl: ISet<nat>, wf: ISet<nat>) -> (ISet<nat>,
    ISet<nat>) {
    let own = tree_set(a, lowest(a, x));
    (local_set(a, x).union(wl), ISet::new(|t: nat| own.contains(t) && !a.nodes[
        x].ancestors.contains(t) && !a.nodes[t].cell).union(wf))
}

/// The code of `wild_access`.
pub proof fn lemma_wild_code(a: AbsState, own: ISet<nat>, root: Option<nat>, wr: bool)
    ensures
        (wild_access(a, own, root, wr).0 == ACCESS_OK) == !wild_ub(a, own, root, wr),
{
}

/// A wildcard access that does not fail, by its sets.
pub proof fn lemma_tree_wild_ok(a: AbsState, src: Option<nat>, wr: bool)
    requires
        tree_wild(a, src, wr) is Ok,
    ensures
        !a.unknown_exposed,
        src is None ==> {
            let w = wild_access(a, ISet::empty(), None, wr);
            &&& !wild_ub(a, ISet::empty(), None, wr)
            &&& tapply(a, w.1, w.2, wr) is Some
            &&& tree_wild(a, src, wr)->Ok_0 == tapply(a, w.1, w.2, wr)->Some_0
        },
        src is Some ==> {
            let x = src->Some_0;
            let r = lowest(a, x);
            let own = tree_set(a, r);
            let w = wild_access(a, own, Some(r), wr);
            let ls = wild_src_sets(a, x, w.1, w.2);
            &&& !wild_ub(a, own, Some(r), wr)
            &&& tapply(a, ls.0, ls.1, wr) is Some
            &&& tree_wild(a, src, wr)->Ok_0 == tapply(a, ls.0, ls.1, wr)->Some_0
        },
{
    reveal(tree_wild);
    match src {
        None => lemma_wild_code(a, ISet::empty(), None, wr),
        Some(x) => {
            let r = lowest(a, x);
            lemma_wild_code(a, tree_set(a, r), Some(r), wr);
        },
    }
}

/// The facts of `ti` about one pair of tags.
pub proof fn lemma_ti_pair(a: AbsState, p: nat, y: nat)
    requires
        ti(a),
        p < a.count,
        a.nodes[p].ancestors.contains(y),
    ensures
        y <= p,
        y < a.count,
        a.nodes[y].main == a.nodes[p].main,
        a.nodes[p].protected ==> !a.nodes[p].cell,
        forall|z: nat| #[trigger] a.nodes[y].ancestors.contains(z) ==> a.nodes[p].ancestors.contains(
            z),
{
    reveal(ti);
    assert(node_ok(a.nodes[p]));
}

pub proof fn lemma_src_closed_pair(a: AbsState, x: nat, wl: ISet<nat>, wf: ISet<nat>, p: nat,
    y: nat)
    requires
        ti(a),
        x < a.count,
        closed_sets(a, wl, wf),
        ({
            let own = tree_set(a, lowest(a, x));
            forall|t: nat, u: nat|
                #![trigger own.contains(t), a.nodes[t].ancestors.contains(u)]
                t < a.count && a.nodes[t].ancestors.contains(u) ==> (own.contains(t)
                    == own.contains(u))
        }),
        p < a.count,
        a.nodes[p].ancestors.contains(y),
        y != p,
        a.nodes[p].protected,
        !a.nodes[y].cell,
    ensures
        ({
            let (l, f) = wild_src_sets(a, x, wl, wf);
            &&& l.contains(p) ==> l.contains(y)
            &&& f.contains(y) ==> l.contains(p) || f.contains(p)
        }),
{
    let own = tree_set(a, lowest(a, x));
    let (l, f) = wild_src_sets(a, x, wl, wf);
    lemma_ti_pair(a, p, y);
    if local_set(a, x).contains(p) {
        lemma_ti_pair(a, x, p);
        assert(a.nodes[x].ancestors.contains(y));
        assert(local_set(a, x).contains(y));
    }
    if wl.contains(p) {
        assert(wl.contains(y));
    }
    if own.contains(y) && !a.nodes[x].ancestors.contains(y) && !a.nodes[y].cell {
        assert(own.contains(p) == own.contains(y));
        if a.nodes[x].ancestors.contains(p) {
            lemma_ti_pair(a, x, p);
        }
        assert(f.contains(p));
    }
    if wf.contains(y) {
        assert(wl.contains(p) || wf.contains(p));
    }
}

/// The sets of an access from a tag `x` of a wildcard tree keep the invariants when the
/// wildcard part does.
pub proof fn lemma_src_closed(a: AbsState, x: nat, wl: ISet<nat>, wf: ISet<nat>)
    requires
        ti(a),
        x < a.count,
        closed_sets(a, wl, wf),
        ({
            let own = tree_set(a, lowest(a, x));
            forall|t: nat, u: nat|
                #![trigger own.contains(t), a.nodes[t].ancestors.contains(u)]
                t < a.count && a.nodes[t].ancestors.contains(u) ==> (own.contains(t)
                    == own.contains(u))
        }),
    ensures
        closed_sets(a, wild_src_sets(a, x, wl, wf).0, wild_src_sets(a, x, wl, wf).1),
{
    let (l, f) = wild_src_sets(a, x, wl, wf);
    assert forall|p: nat, y: nat|
        #![trigger a.nodes[p].ancestors.contains(y), l.contains(p)]
        #![trigger a.nodes[p].ancestors.contains(y), f.contains(y)]
        p < a.count && a.nodes[p].ancestors.contains(y) && y != p && a.nodes[p].protected
            && !a.nodes[y].cell implies (l.contains(p) ==> l.contains(y)) && (f.contains(y)
        ==> l.contains(p) || f.contains(p)) by {
        lemma_src_closed_pair(a, x, wl, wf, p, y);
    }
}

/// A wildcard access that does not fail keeps the tree semantics' invariants.
pub proof fn lemma_wild_ti(a: AbsState, src: Option<nat>, wr: bool)
    requires
        ti(a),
        src is Some ==> src->Some_0 < a.count,
        tree_wild(a, src, wr) is Ok,
    ensures
        ti(tree_wild(a, src, wr)->Ok_0),
        same_tree(a, tree_wild(a, src, wr)->Ok_0),
{
    hide(wild_access);
    lemma_tree_wild_ok(a, src, wr);
    match src {
        None => {
            let w = wild_access(a, ISet::empty(), None, wr);
            lemma_wild_closed(a, ISet::empty(), None, wr);
            lemma_tapply_ti(a, w.1, w.2, wr);
        },
        Some(x) => {
            let r = lowest(a, x);
            let own = tree_set(a, r);
            let w = wild_access(a, own, Some(r), wr);
            lemma_own_closed(a, x);
            lemma_wild_closed(a, own, Some(r), wr);
            lemma_src_closed(a, x, w.1, w.2);
            let ls = wild_src_sets(a, x, w.1, w.2);
            lemma_tapply_ti(a, ls.0, ls.1, wr);
        },
    }
}

/// A tag in an access's local set is initialized and not Disabled after a read.
pub proof fn lemma_read_local(a: AbsState, l: ISet<nat>, f: ISet<nat>, y: nat)
    requires
        y < a.count,
        l.contains(y),
        tapply(a, l, f, false) is Some,
    ensures
        tapply(a, l, f, false)->Some_0.nodes[y].initialized,
        tapply(a, l, f, false)->Some_0.nodes[y].perm != Perm::Disabled,
        same_place(tapply(a, l, f, false)->Some_0.nodes[y], a.nodes[y]),
{
    lemma_tapply(a, l, f, false);
    assert(apply_step(a, l, f, y, false) is Some);
    lemma_apply_step(a, l, f, y, false);
}

/// After the read of a retag through a tag `q` of a wildcard tree, `q`'s ancestors are
/// initialized and not Disabled.
#[verifier::spinoff_prover]
pub proof fn lemma_wild_read_inits(a: AbsState, q: nat)
    requires
        ti(a),
        q < a.count,
        tree_wild(a, Some(eff(a, q)), false) is Ok,
    ensures
        ({
            let b = tree_wild(a, Some(eff(a, q)), false)->Ok_0;
            forall|y: nat| #[trigger] b.nodes[q].ancestors.contains(y) && !b.nodes[y].cell
                ==> b.nodes[y].initialized && b.nodes[y].perm != Perm::Disabled
        }),
{
    hide(wild_access);
    lemma_tree_wild_ok(a, Some(eff(a, q)), false);
    lemma_main_sets(a, q, q);
    let x = eff(a, q);
    let r = lowest(a, x);
    let own = tree_set(a, r);
    let w = wild_access(a, own, Some(r), false);
    let ls = wild_src_sets(a, x, w.1, w.2);
    let b = tapply(a, ls.0, ls.1, false)->Some_0;
    lemma_tapply(a, ls.0, ls.1, false);
    assert(same_place(b.nodes[q], a.nodes[q]));
    assert forall|y: nat| #[trigger] b.nodes[q].ancestors.contains(y) && !b.nodes[y].cell
        implies b.nodes[y].initialized && b.nodes[y].perm != Perm::Disabled by {
        assert(a.nodes[q].ancestors.contains(y));
        lemma_ti_pair(a, q, y);
        lemma_main_sets(a, q, y);
        assert(same_place(b.nodes[y], a.nodes[y]));
        assert(local_set(a, x).contains(y));
        assert(ls.0.contains(y));
        lemma_read_local(a, ls.0, ls.1, y);
    }
}

/// An access that does not fail keeps the invariants.
pub proof fn lemma_access_ti(a: AbsState, p: TPtr, wr: bool)
    requires
        ti(a),
        tree_access(a, p, wr) is Ok,
    ensures
        ti(tree_access(a, p, wr)->Ok_0),
        same_tree(a, tree_access(a, p, wr)->Ok_0),
{
    hide(tree_wild);
    match p {
        TPtr::Int => lemma_wild_ti(a, None, wr),
        TPtr::Tag(e) => {
            lemma_main_sets(a, e, e);
            if a.nodes[eff(a, e)].main {
                lemma_main_closure(a, e);
                lemma_tapply_ti(a, local_set(a, eff(a, e)), foreign_set(a, eff(a, e)), wr);
            } else {
                lemma_wild_ti(a, Some(eff(a, e)), wr);
            }
        },
        TPtr::Unknown => {},
    }
}

/// After the read of a retag through `q`, `q`'s ancestors are initialized and not Disabled.
pub proof fn lemma_retag_read_inits(a: AbsState, q: nat)
    requires
        ti(a),
        q < a.count,
        tree_access(a, TPtr::Tag(q), false) is Ok,
    ensures
        ({
            let b = tree_access(a, TPtr::Tag(q), false)->Ok_0;
            forall|y: nat| #[trigger] b.nodes[q].ancestors.contains(y) && !b.nodes[y].cell
                ==> b.nodes[y].initialized && b.nodes[y].perm != Perm::Disabled
        }),
{
    hide(tree_wild);
    lemma_main_sets(a, q, q);
    if a.nodes[eff(a, q)].main {
        assert(a.nodes[q].main);
        lemma_read_inits(a, q);
    } else {
        lemma_wild_read_inits(a, q);
    }
}

/// A retag that does not fail keeps the invariants.
pub proof fn lemma_retag_ti(a: AbsState, p: TPtr, g: Retag)
    requires
        ti(a),
        tree_retag(a, p, g) is Ok,
    ensures
        ti(tree_retag(a, p, g)->Ok_0),
{
    hide(tree_access);
    let rd = g.covers && !new_is_cell(g);
    let b = if rd {
        tree_access(a, p, false)->Ok_0
    } else {
        a
    };
    if rd {
        lemma_access_ti(a, p, false);
    }
    assert(ti(b));
    match p {
        TPtr::Tag(q) => {
            if q < b.count {
                if rd {
                    lemma_retag_read_inits(a, q);
                    assert(same_tree(a, b));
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

/// The end of a protector that does not fail keeps the invariants.
pub proof fn lemma_end_ti(a: AbsState, p: nat)
    requires
        ti(a),
        tree_end(a, p) is Ok,
    ensures
        ti(tree_end(a, p)->Ok_0),
{
    if p < a.count {
        if !end_cond(a.nodes[p]) {
            lemma_unprotect_ti(a, p);
        } else {
            let l = local_set(a, p);
            let f = end_foreign(a, p);
            let k = a.nodes[p].perm == Perm::Active;
            lemma_end_closure(a, p);
            lemma_tapply_ti(a, l, f, k);
            let b = tapply(a, l, f, k)->Some_0;
            assert(same_tree(a, b));
            lemma_unprotect_ti(b, p);
        }
    }
}

/// An exposure keeps the invariants.
pub proof fn lemma_expose_ti_step(a: AbsState, p: TPtr)
    requires
        ti(a),
    ensures
        tree_expose(a, p) is Ok,
        ti(tree_expose(a, p)->Ok_0),
{
    match p {
        TPtr::Tag(e) => {
            if e < a.count {
                lemma_expose_ti(a, e);
            } else {
                assert(ti(AbsState { unknown_exposed: true, ..a })) by {
                    reveal(ti);
                }
            }
        },
        TPtr::Int => {},
        TPtr::Unknown => {
            assert(ti(AbsState { unknown_exposed: true, ..a })) by {
                reveal(ti);
            }
        },
    }
}

/// Every event that does not fail keeps the invariants.
pub proof fn lemma_step_ti(a: AbsState, ev: TEv)
    requires
        ti(a),
        tree_step(a, ev) is Ok,
    ensures
        ti(tree_step(a, ev)->Ok_0),
{
    match ev {
        TEv::Retag(p, g) => lemma_retag_ti(a, p, g),
        TEv::Access(p, w) => lemma_access_ti(a, p, w),
        TEv::EndProt(t) => lemma_end_ti(a, t),
        TEv::Dealloc(p) => lemma_access_ti(a, p, true),
        TEv::Expose(p) => lemma_expose_ti_step(a, p),
    }
}

/// The invariants hold on every run the tree semantics accepts, wildcard accesses included.
pub proof fn lemma_ti_run(evs: Seq<TEv>)
    requires
        tree_ok(evs),
    ensures
        ti(tree_run(evs)->Ok_0),
    decreases evs.len(),
{
    if evs.len() == 0 {
        lemma_ti_init();
    } else {
        lemma_tree_prefix(evs);
        lemma_ti_run(evs.drop_last());
        lemma_step_ti(tree_run(evs.drop_last())->Ok_0, evs.last());
    }
}

// ---------------------------------------------------------------------------------------------
// The two facts
// ---------------------------------------------------------------------------------------------

/// A tag of the allocation's own tree that is not a `Cell`.
pub open spec fn mtag(a: AbsState, t: nat) -> bool {
    t < a.count && a.nodes[t].main && !a.nodes[t].cell
}

/// Neither tag is an ancestor of the other (a tag is its own ancestor).
pub open spec fn unrel(a: AbsState, p: nat, x: nat) -> bool {
    !a.nodes[p].ancestors.contains(x) && !a.nodes[x].ancestors.contains(p)
}

pub open spec fn res_im(n: Perm) -> bool {
    n matches Perm::Reserved { interior: true, .. }
}

/// Fact 1: no tag unrelated to a protected initialized tag is Active.
pub open spec fn fact1(a: AbsState) -> bool {
    forall|p: nat, x: nat|
        #![trigger mtag(a, p), mtag(a, x)]
        mtag(a, p) && mtag(a, x) && unrel(a, p, x) && a.nodes[p].protected
            && a.nodes[p].initialized ==> a.nodes[x].perm != Perm::Active
}

/// Fact 2: no tag unrelated to a protected Active tag is initialized, unless it is Disabled or
/// an interior-mutable Reserved.
pub open spec fn fact2(a: AbsState) -> bool {
    forall|p: nat, x: nat|
        #![trigger mtag(a, p), mtag(a, x)]
        mtag(a, p) && mtag(a, x) && unrel(a, p, x) && a.nodes[p].protected && a.nodes[p].perm
            == Perm::Active && a.nodes[x].initialized ==> a.nodes[x].perm == Perm::Disabled
            || res_im(a.nodes[x].perm)
}

/// One tag's transitions, as the facts use them.
pub proof fn lemma_kstep_facts(n: WNode, k: K, wr: bool)
    requires
        wn_ok(n),
    ensures
        k is F && n.protected && n.perm == Perm::Active ==> kstep(n, k, wr) is None,
        k is F && wr && n.protected && n.initialized && n.perm != Perm::Disabled ==> kstep(n, k,
            wr) is None,
        kstep(n, k, wr) is Some ==> {
            let m = kstep(n, k, wr)->Some_0;
            &&& m.protected == n.protected
            &&& k is F ==> m.perm != Perm::Active && m.initialized == n.initialized
            &&& k is L ==> m.initialized
            &&& k is N ==> m == n
            &&& k is L && !wr ==> (m.perm == Perm::Active) == (n.perm == Perm::Active)
            &&& k is F && wr ==> m.perm == Perm::Disabled || res_im(m.perm)
            &&& k is F && (n.perm == Perm::Disabled || res_im(n.perm)) ==> m.perm
                == Perm::Disabled || res_im(m.perm)
        },
{
}

/// The kinds of an access separate unrelated tags: if one is local, the other is foreign.
pub open spec fn sep_sets(a: AbsState, l: ISet<nat>, f: ISet<nat>) -> bool {
    forall|p: nat, x: nat|
        #![trigger mtag(a, p), mtag(a, x)]
        mtag(a, p) && mtag(a, x) && unrel(a, p, x) && kof(l, f, x) is L ==> kof(l, f, p) is F
}

pub proof fn lemma_facts_pair(a: AbsState, l: ISet<nat>, f: ISet<nat>, wr: bool, p: nat, x: nat)
    requires
        ti(a),
        fact1(a),
        fact2(a),
        sep_sets(a, l, f),
        tapply(a, l, f, wr) is Some,
        mtag(a, p),
        mtag(a, x),
        unrel(a, p, x),
    ensures
        ({
            let b = tapply(a, l, f, wr)->Some_0;
            &&& b.nodes[p].protected && b.nodes[p].initialized ==> b.nodes[x].perm != Perm::Active
            &&& b.nodes[p].protected && b.nodes[p].perm == Perm::Active && b.nodes[x].initialized
                ==> b.nodes[x].perm == Perm::Disabled || res_im(b.nodes[x].perm)
        }),
{
    reveal(ti);
    lemma_tapply(a, l, f, wr);
    let b = tapply(a, l, f, wr)->Some_0;
    assert(node_ok(a.nodes[p]) && node_ok(a.nodes[x]));
    let np = of_node(a.nodes[p]);
    let nx = of_node(a.nodes[x]);
    let kp = kof(l, f, p);
    let kx = kof(l, f, x);
    assert(apply_step(a, l, f, p, wr) is Some && apply_step(a, l, f, x, wr) is Some);
    lemma_apply_step(a, l, f, p, wr);
    lemma_apply_step(a, l, f, x, wr);
    lemma_kstep_facts(np, kp, wr);
    lemma_kstep_facts(nx, kx, wr);
    assert(of_node(b.nodes[p]) == kstep(np, kp, wr)->Some_0);
    assert(of_node(b.nodes[x]) == kstep(nx, kx, wr)->Some_0);
    if kx is L {
        assert(kp is F);
    }
    if kp is L {
        assert(unrel(a, x, p));
        assert(kx is F);
    }
    assert(mtag(a, p) && mtag(a, x));
}

/// An access that separates unrelated tags keeps the facts.
pub proof fn lemma_facts_apply(a: AbsState, l: ISet<nat>, f: ISet<nat>, wr: bool)
    requires
        ti(a),
        fact1(a),
        fact2(a),
        sep_sets(a, l, f),
        tapply(a, l, f, wr) is Some,
    ensures
        fact1(tapply(a, l, f, wr)->Some_0),
        fact2(tapply(a, l, f, wr)->Some_0),
{
    lemma_tapply(a, l, f, wr);
    let b = tapply(a, l, f, wr)->Some_0;
    assert forall|p: nat, x: nat|
        #![trigger mtag(b, p), mtag(b, x)]
        mtag(b, p) && mtag(b, x) && unrel(b, p, x) && b.nodes[p].protected
            && b.nodes[p].initialized implies b.nodes[x].perm != Perm::Active by {
        assert(same_place(b.nodes[p], a.nodes[p]) && same_place(b.nodes[x], a.nodes[x]));
        lemma_facts_pair(a, l, f, wr, p, x);
    }
    assert forall|p: nat, x: nat|
        #![trigger mtag(b, p), mtag(b, x)]
        mtag(b, p) && mtag(b, x) && unrel(b, p, x) && b.nodes[p].protected && b.nodes[p].perm
            == Perm::Active && b.nodes[x].initialized implies b.nodes[x].perm == Perm::Disabled
        || res_im(b.nodes[x].perm) by {
        assert(same_place(b.nodes[p], a.nodes[p]) && same_place(b.nodes[x], a.nodes[x]));
        lemma_facts_pair(a, l, f, wr, p, x);
    }
}

/// Two ancestors of one tag are related.
pub proof fn lemma_chain(a: AbsState, c: nat, p: nat, x: nat)
    requires
        ti(a),
        c < a.count,
        a.nodes[c].ancestors.contains(p),
        a.nodes[c].ancestors.contains(x),
    ensures
        !unrel(a, p, x),
{
    reveal(ti);
    if p <= x {
        assert(a.nodes[x].ancestors.contains(p));
    } else {
        assert(a.nodes[p].ancestors.contains(x));
    }
}

/// An ordinary access separates unrelated tags.
pub proof fn lemma_sep_main(a: AbsState, e: nat)
    requires
        ti(a),
        e < a.count,
    ensures
        sep_sets(a, local_set(a, eff(a, e)), foreign_set(a, eff(a, e))),
{
    let l = local_set(a, eff(a, e));
    let f = foreign_set(a, eff(a, e));
    assert forall|p: nat, x: nat|
        #![trigger mtag(a, p), mtag(a, x)]
        mtag(a, p) && mtag(a, x) && unrel(a, p, x) && kof(l, f, x) is L implies kof(l, f,
        p) is F by {
        lemma_main_sets(a, e, x);
        lemma_main_sets(a, e, p);
        if l.contains(p) {
            lemma_chain(a, e, p, x);
        }
    }
}

/// A wildcard access that does not fail separates unrelated tags of the allocation's tree:
/// its local tags there are ancestors of every candidate of that tree.
pub proof fn lemma_sep_wild(a: AbsState, own: ISet<nat>, root: Option<nat>, wr: bool,
    l: ISet<nat>, f: ISet<nat>)
    requires
        ti(a),
        !wild_ub(a, own, root, wr),
        forall|t: nat| #[trigger] own.contains(t) ==> t < a.count && !a.nodes[t].main,
        forall|t: nat| mtag(a, t) ==> (#[trigger] l.contains(t)) == wild_access(a, own, root,
            wr).1.contains(t),
        forall|t: nat| mtag(a, t) ==> (#[trigger] f.contains(t)) == wild_access(a, own, root,
            wr).2.contains(t),
    ensures
        sep_sets(a, l, f),
{
    let (wc, wl, wf) = wild_access(a, own, root, wr);
    let c0 = choose|c: nat| #[trigger] wmain_cand(a, own, c, wr);
    assert(wmain_cand(a, own, c0, wr));
    assert forall|p: nat, x: nat|
        #![trigger mtag(a, p), mtag(a, x)]
        mtag(a, p) && mtag(a, x) && unrel(a, p, x) && kof(l, f, x) is L implies kof(l, f,
        p) is F by {
        assert(l.contains(x) == wl.contains(x));
        assert(l.contains(p) == wl.contains(p));
        assert(f.contains(p) == wf.contains(p));
        assert(wmain_local(a, own, x, wr));
        if wl.contains(p) {
            assert(a.nodes[c0].ancestors.contains(p) && a.nodes[c0].ancestors.contains(x));
            lemma_chain(a, c0, p, x);
        }
        if wany(a, own, p, wr) {
            let c = choose|c: nat| #[trigger] wcand(a, own, c, wr) && a.nodes[
                c].ancestors.contains(p);
            lemma_ti_pair(a, c, p);
            assert(wmain_cand(a, own, c, wr));
            assert(a.nodes[c].ancestors.contains(x));
            lemma_chain(a, c, p, x);
        }
        assert(!own.contains(p));
        assert(wf.contains(p));
    }
}

/// The end of a protector separates unrelated tags of the allocation's tree.
pub proof fn lemma_sep_end(a: AbsState, q: nat)
    requires
        ti(a),
        q < a.count,
    ensures
        sep_sets(a, local_set(a, q), end_foreign(a, q)),
{
    reveal(end_foreign);
    let l = local_set(a, q);
    let f = end_foreign(a, q);
    assert forall|p: nat, x: nat|
        #![trigger mtag(a, p), mtag(a, x)]
        mtag(a, p) && mtag(a, x) && unrel(a, p, x) && kof(l, f, x) is L implies kof(l, f,
        p) is F by {
        if l.contains(p) {
            lemma_chain(a, q, p, x);
        }
        if desc_of(a, q, p) {
            lemma_ti_pair(a, p, q);
            assert(a.nodes[p].ancestors.contains(x));
        }
        assert(!end_skipped(a, q, p));
    }
}

/// An access that does not fail keeps the facts.
pub proof fn lemma_facts_access(a: AbsState, p: TPtr, wr: bool)
    requires
        ti(a),
        fact1(a),
        fact2(a),
        tree_access(a, p, wr) is Ok,
    ensures
        fact1(tree_access(a, p, wr)->Ok_0),
        fact2(tree_access(a, p, wr)->Ok_0),
{
    hide(wild_access);
    match p {
        TPtr::Int => {
            lemma_tree_wild_ok(a, None, wr);
            let w = wild_access(a, ISet::empty(), None, wr);
            lemma_sep_wild(a, ISet::empty(), None, wr, w.1, w.2);
            lemma_facts_apply(a, w.1, w.2, wr);
        },
        TPtr::Tag(e) => {
            lemma_main_sets(a, e, e);
            if a.nodes[eff(a, e)].main {
                lemma_sep_main(a, e);
                lemma_facts_apply(a, local_set(a, eff(a, e)), foreign_set(a, eff(a, e)), wr);
            } else {
                let x = eff(a, e);
                lemma_tree_wild_ok(a, Some(x), wr);
                lemma_lowest(a, x);
                let r = lowest(a, x);
                let own = tree_set(a, r);
                let w = wild_access(a, own, Some(r), wr);
                let ls = wild_src_sets(a, x, w.1, w.2);
                assert forall|t: nat| #[trigger] own.contains(t) implies t < a.count
                    && !a.nodes[t].main by {
                    lemma_ti_pair(a, t, r);
                    lemma_ti_pair(a, x, r);
                }
                assert forall|t: nat| mtag(a, t) implies (#[trigger] ls.0.contains(t))
                    == w.1.contains(t) by {
                    if local_set(a, x).contains(t) {
                        lemma_ti_pair(a, x, t);
                    }
                }
                assert forall|t: nat| mtag(a, t) implies (#[trigger] ls.1.contains(t))
                    == w.2.contains(t) by {
                    if own.contains(t) {
                        lemma_ti_pair(a, t, r);
                        lemma_ti_pair(a, x, r);
                    }
                }
                lemma_sep_wild(a, own, Some(r), wr, ls.0, ls.1);
                lemma_facts_apply(a, ls.0, ls.1, wr);
            }
        },
        TPtr::Unknown => {},
    }
}

/// After the read of a retag through a tag `q` of the allocation's tree, no tag outside `q`'s
/// ancestors is Active.
pub proof fn lemma_read_not_active(a: AbsState, q: nat)
    requires
        ti(a),
        q < a.count,
        a.nodes[eff(a, q)].main,
        tree_access(a, TPtr::Tag(q), false) is Ok,
    ensures
        ({
            let b = tree_access(a, TPtr::Tag(q), false)->Ok_0;
            &&& b.nodes[q].ancestors == a.nodes[q].ancestors
            &&& forall|t: nat| #[trigger] mtag(b, t) && !b.nodes[q].ancestors.contains(t)
                ==> b.nodes[t].perm != Perm::Active
        }),
{
    lemma_main_sets(a, q, q);
    let l = local_set(a, eff(a, q));
    let f = foreign_set(a, eff(a, q));
    lemma_tapply(a, l, f, false);
    let b = tapply(a, l, f, false)->Some_0;
    assert(same_place(b.nodes[q], a.nodes[q]));
    assert forall|t: nat| #[trigger] mtag(b, t) && !b.nodes[q].ancestors.contains(t) implies
        b.nodes[t].perm != Perm::Active by {
        assert(same_place(b.nodes[t], a.nodes[t]));
        lemma_main_sets(a, q, t);
        assert(f.contains(t) && !l.contains(t));
        assert(apply_step(a, l, f, t, false) is Some);
        lemma_apply_step(a, l, f, t, false);
        reveal(ti);
        assert(node_ok(a.nodes[t]));
        lemma_kstep_facts(of_node(a.nodes[t]), K::F, false);
    }
}

/// A protector's end unprotects its tag: the facts stay.
pub proof fn lemma_facts_unprotect(b: AbsState, q: nat)
    requires
        fact1(b),
        fact2(b),
        q < b.count,
    ensures
        fact1(set_node(b, q, unprotect(b.nodes[q]))),
        fact2(set_node(b, q, unprotect(b.nodes[q]))),
{
    let c = set_node(b, q, unprotect(b.nodes[q]));
    assert forall|t: nat| #[trigger] mtag(c, t) == mtag(b, t) by {}
    assert forall|p: nat, x: nat|
        #![trigger mtag(c, p), mtag(c, x)]
        mtag(c, p) && mtag(c, x) && unrel(c, p, x) && c.nodes[p].protected
            && c.nodes[p].initialized implies c.nodes[x].perm != Perm::Active by {
        assert(mtag(b, p) && mtag(b, x) && unrel(b, p, x));
    }
    assert forall|p: nat, x: nat|
        #![trigger mtag(c, p), mtag(c, x)]
        mtag(c, p) && mtag(c, x) && unrel(c, p, x) && c.nodes[p].protected && c.nodes[p].perm
            == Perm::Active && c.nodes[x].initialized implies c.nodes[x].perm == Perm::Disabled
        || res_im(c.nodes[x].perm) by {
        assert(mtag(b, p) && mtag(b, x) && unrel(b, p, x));
    }
}

/// A retag that does not fail keeps the facts: the new tag is not Active, and its read made
/// every tag outside its parent's ancestors not Active.
pub proof fn lemma_facts_retag(a: AbsState, p: TPtr, g: Retag)
    requires
        ti(a),
        fact1(a),
        fact2(a),
        tree_retag(a, p, g) is Ok,
    ensures
        fact1(tree_retag(a, p, g)->Ok_0),
        fact2(tree_retag(a, p, g)->Ok_0),
{
    hide(tree_access);
    let rd = g.covers && !new_is_cell(g);
    let b = if rd {
        tree_access(a, p, false)->Ok_0
    } else {
        a
    };
    if rd {
        lemma_access_ti(a, p, false);
        lemma_facts_access(a, p, false);
    }
    match p {
        TPtr::Tag(q) => {
            if q < b.count {
                lemma_add_node_ti_shape(b, Some(q), g);
                let n = b.count;
                let c = add_node(b, new_node(b, Some(q), n, g));
                if rd && a.nodes[eff(a, q)].main {
                    lemma_read_not_active(a, q);
                }
                lemma_main_sets(a, q, q);
                assert forall|t: nat| t < n implies #[trigger] mtag(c, t) == mtag(b, t) by {}
                assert forall|t: nat| t < n implies !(#[trigger] c.nodes[t].ancestors.contains(n))
                    by {
                    reveal(ti);
                }
                assert forall|pp: nat, x: nat|
                    #![trigger mtag(c, pp), mtag(c, x)]
                    mtag(c, pp) && mtag(c, x) && unrel(c, pp, x) && c.nodes[pp].protected
                        && c.nodes[pp].initialized implies c.nodes[x].perm != Perm::Active by {
                    if pp < n && x < n {
                        assert(mtag(b, pp) && mtag(b, x) && unrel(b, pp, x));
                    } else if pp == n && x < n {
                        assert(!b.nodes[q].ancestors.contains(x));
                        assert(mtag(b, x));
                    }
                }
                assert forall|pp: nat, x: nat|
                    #![trigger mtag(c, pp), mtag(c, x)]
                    mtag(c, pp) && mtag(c, x) && unrel(c, pp, x) && c.nodes[pp].protected
                        && c.nodes[pp].perm == Perm::Active && c.nodes[x].initialized implies c.nodes[
                    x].perm == Perm::Disabled || res_im(c.nodes[x].perm) by {
                    if pp < n && x < n {
                        assert(mtag(b, pp) && mtag(b, x) && unrel(b, pp, x));
                    } else if x == n && pp < n {
                        assert(!b.nodes[q].ancestors.contains(pp));
                        assert(mtag(b, pp));
                    }
                }
            }
        },
        TPtr::Int => {
            if !new_is_cell(g) {
                lemma_add_node_ti_shape(b, None, g);
                let n = b.count;
                let c = add_node(b, new_node(b, None, n, g));
                assert forall|t: nat| t < n implies #[trigger] mtag(c, t) == mtag(b, t) by {}
                assert(!mtag(c, n));
                assert forall|pp: nat, x: nat|
                    #![trigger mtag(c, pp), mtag(c, x)]
                    mtag(c, pp) && mtag(c, x) && unrel(c, pp, x) && c.nodes[pp].protected
                        && c.nodes[pp].initialized implies c.nodes[x].perm != Perm::Active by {
                    assert(mtag(b, pp) && mtag(b, x) && unrel(b, pp, x));
                }
                assert forall|pp: nat, x: nat|
                    #![trigger mtag(c, pp), mtag(c, x)]
                    mtag(c, pp) && mtag(c, x) && unrel(c, pp, x) && c.nodes[pp].protected
                        && c.nodes[pp].perm == Perm::Active && c.nodes[x].initialized implies c.nodes[
                    x].perm == Perm::Disabled || res_im(c.nodes[x].perm) by {
                    assert(mtag(b, pp) && mtag(b, x) && unrel(b, pp, x));
                }
            }
        },
        TPtr::Unknown => {},
    }
}

/// The node a retag adds, and the old nodes unchanged (`lemma_add_node_ti` without its premise).
pub proof fn lemma_add_node_ti_shape(b: AbsState, q: Option<nat>, g: Retag)
    ensures
        ({
            let c = add_node(b, new_node(b, q, b.count, g));
            &&& c.count == b.count + 1
            &&& c.nodes[b.count] == new_node(b, q, b.count, g)
            &&& forall|t: nat| t < b.count ==> #[trigger] c.nodes[t] == b.nodes[t]
        }),
{
}

/// The end of a protector that does not fail keeps the facts.
pub proof fn lemma_facts_end(a: AbsState, q: nat)
    requires
        ti(a),
        fact1(a),
        fact2(a),
        tree_end(a, q) is Ok,
    ensures
        fact1(tree_end(a, q)->Ok_0),
        fact2(tree_end(a, q)->Ok_0),
{
    if q < a.count {
        if !end_cond(a.nodes[q]) {
            lemma_facts_unprotect(a, q);
        } else {
            let l = local_set(a, q);
            let f = end_foreign(a, q);
            let k = a.nodes[q].perm == Perm::Active;
            lemma_sep_end(a, q);
            lemma_facts_apply(a, l, f, k);
            let b = tapply(a, l, f, k)->Some_0;
            lemma_tapply(a, l, f, k);
            lemma_facts_unprotect(b, q);
        }
    }
}

/// An exposure keeps the facts: it changes no permission.
pub proof fn lemma_facts_expose(a: AbsState, p: TPtr)
    requires
        ti(a),
        fact1(a),
        fact2(a),
    ensures
        fact1(tree_expose(a, p)->Ok_0),
        fact2(tree_expose(a, p)->Ok_0),
{
    match p {
        TPtr::Tag(e) => {
            if e < a.count {
                let x = e;
                let c = set_node(a, x, Node { exposed: true, ..a.nodes[x] });
                assert forall|t: nat| #[trigger] mtag(c, t) == mtag(a, t) by {}
                assert forall|pp: nat, y: nat|
                    #![trigger mtag(c, pp), mtag(c, y)]
                    mtag(c, pp) && mtag(c, y) && unrel(c, pp, y) && c.nodes[pp].protected
                        && c.nodes[pp].initialized implies c.nodes[y].perm != Perm::Active by {
                    assert(mtag(a, pp) && mtag(a, y) && unrel(a, pp, y));
                }
                assert forall|pp: nat, y: nat|
                    #![trigger mtag(c, pp), mtag(c, y)]
                    mtag(c, pp) && mtag(c, y) && unrel(c, pp, y) && c.nodes[pp].protected
                        && c.nodes[pp].perm == Perm::Active && c.nodes[y].initialized implies c.nodes[
                    y].perm == Perm::Disabled || res_im(c.nodes[y].perm) by {
                    assert(mtag(a, pp) && mtag(a, y) && unrel(a, pp, y));
                }
            } else {
                let c = AbsState { unknown_exposed: true, ..a };
                assert forall|t: nat| #[trigger] mtag(c, t) == mtag(a, t) by {}
            }
        },
        TPtr::Int => {},
        TPtr::Unknown => {
            let c = AbsState { unknown_exposed: true, ..a };
            assert forall|t: nat| #[trigger] mtag(c, t) == mtag(a, t) by {}
        },
    }
}

/// Every event that does not fail keeps the facts.
pub proof fn lemma_facts_step(a: AbsState, ev: TEv)
    requires
        ti(a),
        fact1(a),
        fact2(a),
        tree_step(a, ev) is Ok,
    ensures
        fact1(tree_step(a, ev)->Ok_0),
        fact2(tree_step(a, ev)->Ok_0),
{
    match ev {
        TEv::Retag(p, g) => lemma_facts_retag(a, p, g),
        TEv::Access(p, w) => lemma_facts_access(a, p, w),
        TEv::EndProt(t) => lemma_facts_end(a, t),
        TEv::Dealloc(p) => lemma_facts_access(a, p, true),
        TEv::Expose(p) => lemma_facts_expose(a, p),
    }
}

/// Theorem 9 (the two facts). On every run the tree semantics accepts, with or without pointers
/// created from integers, for two unrelated tags of the allocation's own tree:
/// - if one is protected and initialized, the other is not Active;
/// - if one is protected and Active, the other is not initialized, unless it is Disabled or an
///   interior-mutable Reserved.
pub proof fn theorem_facts(evs: Seq<TEv>)
    requires
        tree_ok(evs),
    ensures
        fact1(tree_run(evs)->Ok_0),
        fact2(tree_run(evs)->Ok_0),
    decreases evs.len(),
{
    if evs.len() == 0 {
        let a = tree_init();
        assert forall|t: nat| #[trigger] mtag(a, t) implies t == 0 by {}
    } else {
        lemma_tree_prefix(evs);
        theorem_facts(evs.drop_last());
        lemma_ti_run(evs.drop_last());
        lemma_facts_step(tree_run(evs.drop_last())->Ok_0, evs.last());
    }
}

// ---------------------------------------------------------------------------------------------
// Skipped protector ends
// ---------------------------------------------------------------------------------------------

/// How the protector end access of `q` may change a tag `x` unrelated to `q`: a write end
/// disables `x` while it is not initialized; a read end makes `x` conflicted while it is a
/// protected Reserved.
pub open spec fn end_change_ok(q: Node, x: Node, y: Node) -> bool {
    ||| of_node(y) == of_node(x)
    ||| q.perm == Perm::Active && y.perm == Perm::Disabled && !x.initialized && x.perm
        != Perm::Disabled && !res_im(x.perm)
    ||| q.perm != Perm::Active && x.protected && (x.perm matches Perm::Reserved {
        conflicted: false,
        ..
    }) && (y.perm matches Perm::Reserved { conflicted: true, .. })
}

/// Theorem 10 (skipped protector ends). In a state of a run the tree accepts, when the end of
/// the protector of a tag `q` of the allocation's tree performs its access, every tag of that
/// tree unrelated to `q` changes at most as `end_change_ok` says. So a monitor that skips the
/// end (because it does not follow `q`) only misses a disabling of a tag that is not
/// initialized (`maybe_disabled`) or a conflict of a protected tag (which its own end, in the
/// same return, removes; the frame discipline A5 below).
pub proof fn theorem_skipped_end(a: AbsState, q: nat, x: nat)
    requires
        ti(a),
        fact1(a),
        fact2(a),
        q < a.count,
        end_cond(a.nodes[q]),
        a.nodes[q].main,
        mtag(a, x),
        unrel(a, q, x),
        tapply(a, local_set(a, q), end_foreign(a, q), a.nodes[q].perm == Perm::Active) is Some,
    ensures
        end_change_ok(a.nodes[q], a.nodes[x], tapply(a, local_set(a, q), end_foreign(a, q),
            a.nodes[q].perm == Perm::Active)->Some_0.nodes[x]),
{
    reveal(end_foreign);
    let l = local_set(a, q);
    let f = end_foreign(a, q);
    let k = a.nodes[q].perm == Perm::Active;
    lemma_tapply(a, l, f, k);
    let b = tapply(a, l, f, k)->Some_0;
    assert(!l.contains(x));
    assert(!desc_of(a, q, x));
    assert(f.contains(x));
    assert(kof(l, f, x) is F);
    assert(apply_step(a, l, f, x, k) is Some);
    lemma_apply_step(a, l, f, x, k);
    reveal(ti);
    assert(node_ok(a.nodes[x]) && node_ok(a.nodes[q]));
    assert(mtag(a, q) && mtag(a, x));
    assert(unrel(a, x, q));
    lemma_kstep_facts(of_node(a.nodes[x]), K::F, k);
}

// ---------------------------------------------------------------------------------------------
// The root
// ---------------------------------------------------------------------------------------------

/// The allocation's root (tag 0) is Active, unprotected, not a `Cell`, and an ancestor of every
/// tag of the allocation's tree.
pub open spec fn root_ok(a: AbsState) -> bool {
    &&& 0 < a.count
    &&& a.nodes[0nat].main && !a.nodes[0nat].cell && !a.nodes[0nat].protected
    &&& a.nodes[0nat].perm == Perm::Active
    &&& forall|t: nat| t < a.count && a.nodes[t].main ==> #[trigger] a.nodes[t].ancestors.contains(
        0nat)
}

/// An access local to the root keeps `root_ok`.
pub proof fn lemma_root_apply(a: AbsState, l: ISet<nat>, f: ISet<nat>, wr: bool)
    requires
        root_ok(a),
        l.contains(0nat),
        tapply(a, l, f, wr) is Some,
    ensures
        root_ok(tapply(a, l, f, wr)->Some_0),
{
    lemma_tapply(a, l, f, wr);
    let b = tapply(a, l, f, wr)->Some_0;
    assert(apply_step(a, l, f, 0nat, wr) is Some);
    lemma_apply_step(a, l, f, 0nat, wr);
    assert forall|t: nat| t < b.count && b.nodes[t].main implies #[trigger] b.nodes[
        t].ancestors.contains(0nat) by {
        assert(same_place(b.nodes[t], a.nodes[t]));
    }
}

/// The root is local to every access of the allocation's tree that does not fail.
pub proof fn lemma_root_access(a: AbsState, p: TPtr, wr: bool)
    requires
        ti(a),
        root_ok(a),
        tree_access(a, p, wr) is Ok,
    ensures
        root_ok(tree_access(a, p, wr)->Ok_0),
{
    hide(wild_access);
    match p {
        TPtr::Int => {
            lemma_tree_wild_ok(a, None, wr);
            let w = wild_access(a, ISet::empty(), None, wr);
            reveal(wild_access);
            assert(wmain_local(a, ISet::empty(), 0nat, wr));
            lemma_root_apply(a, w.1, w.2, wr);
        },
        TPtr::Tag(e) => {
            lemma_main_sets(a, e, e);
            let x = eff(a, e);
            if a.nodes[x].main {
                lemma_main_sets(a, e, 0nat);
                assert(a.nodes[e].ancestors.contains(0nat));
                lemma_root_apply(a, local_set(a, x), foreign_set(a, x), wr);
            } else {
                lemma_tree_wild_ok(a, Some(x), wr);
                let r = lowest(a, x);
                let own = tree_set(a, r);
                let w = wild_access(a, own, Some(r), wr);
                let ls = wild_src_sets(a, x, w.1, w.2);
                reveal(wild_access);
                assert(wmain_local(a, own, 0nat, wr));
                lemma_root_apply(a, ls.0, ls.1, wr);
            }
        },
        TPtr::Unknown => {},
    }
}

/// Every event that does not fail keeps `root_ok`.
pub proof fn lemma_root_step(a: AbsState, ev: TEv)
    requires
        ti(a),
        root_ok(a),
        tree_step(a, ev) is Ok,
    ensures
        root_ok(tree_step(a, ev)->Ok_0),
{
    hide(tree_access);
    match ev {
        TEv::Retag(p, g) => {
            let rd = g.covers && !new_is_cell(g);
            let b = if rd {
                tree_access(a, p, false)->Ok_0
            } else {
                a
            };
            if rd {
                lemma_root_access(a, p, false);
                lemma_access_ti(a, p, false);
            }
            match p {
                TPtr::Tag(q) => {
                    if q < b.count {
                        lemma_add_node_ti_shape(b, Some(q), g);
                    }
                },
                TPtr::Int => {
                    if !new_is_cell(g) {
                        lemma_add_node_ti_shape(b, None, g);
                    }
                },
                TPtr::Unknown => {},
            }
        },
        TEv::Access(p, w) => lemma_root_access(a, p, w),
        TEv::EndProt(q) => {
            if q < a.count && end_cond(a.nodes[q]) {
                let l = local_set(a, q);
                let f = end_foreign(a, q);
                let k = a.nodes[q].perm == Perm::Active;
                lemma_root_apply(a, l, f, k);
                lemma_tapply(a, l, f, k);
            }
        },
        TEv::Dealloc(p) => lemma_root_access(a, p, true),
        TEv::Expose(p) => {
            if p is Tag && p->Tag_0 < a.count {
                lemma_main_sets(a, p->Tag_0, p->Tag_0);
            }
        },
    }
}

pub proof fn lemma_root_run(evs: Seq<TEv>)
    requires
        tree_ok(evs),
    ensures
        root_ok(tree_run(evs)->Ok_0),
    decreases evs.len(),
{
    if evs.len() > 0 {
        lemma_tree_prefix(evs);
        lemma_root_run(evs.drop_last());
        lemma_ti_run(evs.drop_last());
        lemma_root_step(tree_run(evs.drop_last())->Ok_0, evs.last());
    }
}

// ---------------------------------------------------------------------------------------------
// The wildcard decision from the watched tags, for any number of slots
// ---------------------------------------------------------------------------------------------

/// The root was exposed.
pub open spec fn rx(a: AbsState) -> bool {
    a.nodes[0nat].exposed
}

/// Every exposed tag (an exposed `Cell` included) is the root or one of the watched tags `s`:
/// what the slots must hold for the monitor to decide a wildcard access (otherwise it fails
/// closed, `many_exposed`).
pub open spec fn exposed_in(a: AbsState, s: ISet<nat>) -> bool {
    forall|x: nat| x < a.count && #[trigger] a.nodes[x].exposed ==> x == 0 || s.contains(x)
}

/// The decision computed from the watched tags `s` (the slots `W`, `T`, `E1`..`Ek`) and the root
/// alone, as `watched_wildcard` computes it on the slots: the candidates of the allocation's
/// tree, its tags above every candidate, the tags above some candidate.
pub open spec fn sw_mcand(a: AbsState, s: ISet<nat>, own: ISet<nat>, wr: bool, c: nat) -> bool {
    s.contains(c) && wmain_cand(a, own, c, wr)
}

pub open spec fn sw_cand(a: AbsState, s: ISet<nat>, own: ISet<nat>, wr: bool, c: nat) -> bool {
    s.contains(c) && wcand(a, own, c, wr)
}

pub open spec fn sw_main_local(a: AbsState, s: ISet<nat>, own: ISet<nat>, wr: bool, t: nat)
    -> bool {
    &&& !rx(a)
    &&& s.contains(t)
    &&& mtag(a, t)
    &&& forall|c: nat| #[trigger] sw_mcand(a, s, own, wr, c) ==> a.nodes[c].ancestors.contains(t)
}

pub open spec fn sw_any(a: AbsState, s: ISet<nat>, own: ISet<nat>, wr: bool, t: nat) -> bool {
    exists|c: nat| #[trigger] sw_cand(a, s, own, wr, c) && a.nodes[c].ancestors.contains(t)
}

pub open spec fn sw_foreign(a: AbsState, s: ISet<nat>, own: ISet<nat>, root: Option<nat>,
    wr: bool, t: nat) -> bool {
    &&& s.contains(t) && t < a.count && !own.contains(t) && !a.nodes[t].cell
    &&& !sw_main_local(a, s, own, wr, t)
    &&& !sw_any(a, s, own, wr, t) || (root is Some && t > root->Some_0)
}

/// Undefined behavior as the slots see it: no candidate of the allocation's tree (and the root
/// not exposed); from a wildcard tree rooted at `r`, every such candidate younger than `r`, or
/// a slot above every candidate younger than `r`.
pub open spec fn sw_ub(a: AbsState, s: ISet<nat>, own: ISet<nat>, root: Option<nat>, wr: bool)
    -> bool {
    ||| !rx(a) && forall|c: nat| !#[trigger] sw_mcand(a, s, own, wr, c)
    ||| root is Some && !rx(a) && forall|c: nat| #[trigger] sw_mcand(a, s, own, wr, c) ==> c
        > root->Some_0
    ||| root is Some && exists|t: nat| #[trigger] sw_main_local(a, s, own, wr, t) && t
        > root->Some_0
}

/// The root is a candidate of every access when it is exposed.
pub proof fn lemma_root_cand(a: AbsState, own: ISet<nat>, wr: bool)
    requires
        root_ok(a),
        !own.contains(0nat),
        rx(a),
    ensures
        wmain_cand(a, own, 0nat, wr),
{
}

/// Theorem 11 (the wildcard decision from the slots, for any number of slots). Let `s` be the
/// watched tags (`W`, `T` and the exposure slots `E1`..`Ek`, for any `k`), not containing the
/// root, and every exposed tag the root or in `s`. Then the decision computed from `s` alone is
/// the tree's, on the watched tags:
/// - if the slots see undefined behavior, so does the tree;
/// - if the tree sees undefined behavior, so do the slots, unless the only witness is a tag above
///   every candidate, younger than the source tree's root, that no slot holds (the instance whose
///   `W` holds it decides);
/// - if the access does not fail, a watched tag is local, foreign, or neither exactly as in the
///   tree.
pub proof fn theorem_wild_slots(a: AbsState, s: ISet<nat>, own: ISet<nat>, root: Option<nat>,
    wr: bool)
    requires
        ti(a),
        root_ok(a),
        exposed_in(a, s),
        !s.contains(0nat),
        forall|t: nat| #[trigger] own.contains(t) ==> !a.nodes[t].main,
    ensures
        sw_ub(a, s, own, root, wr) ==> wild_ub(a, own, root, wr),
        wild_ub(a, own, root, wr) ==> sw_ub(a, s, own, root, wr) || (root is Some && exists|t: nat|
            !s.contains(t) && #[trigger] wmain_local(a, own, t, wr) && t > root->Some_0),
        !wild_ub(a, own, root, wr) ==> forall|t: nat| #[trigger] s.contains(t) ==> {
            &&& wild_access(a, own, root, wr).1.contains(t) == sw_main_local(a, s, own, wr, t)
            &&& wild_access(a, own, root, wr).2.contains(t) == sw_foreign(a, s, own, root, wr, t)
        },
{
    // A candidate of the allocation's tree is the root or watched.
    assert forall|c: nat| #[trigger] wmain_cand(a, own, c, wr) implies c == 0 || sw_mcand(a, s,
        own, wr, c) by {}
    assert forall|c: nat| #[trigger] wcand(a, own, c, wr) implies c == 0 || sw_cand(a, s, own,
        wr, c) by {}
    if rx(a) {
        lemma_root_cand(a, own, wr);
    }
    // (1)
    if sw_ub(a, s, own, root, wr) {
        if !rx(a) && forall|c: nat| !#[trigger] sw_mcand(a, s, own, wr, c) {
            assert forall|c: nat| !#[trigger] wmain_cand(a, own, c, wr) by {
                if wmain_cand(a, own, c, wr) {
                    assert(sw_mcand(a, s, own, wr, c));
                }
            }
        } else if root is Some && !rx(a) && forall|c: nat| #[trigger] sw_mcand(a, s, own, wr, c)
            ==> c > root->Some_0 {
            assert forall|c: nat| #[trigger] wmain_cand(a, own, c, wr) implies c > root->Some_0
                by {
                assert(sw_mcand(a, s, own, wr, c));
            }
        } else {
            let t = choose|t: nat| #[trigger] sw_main_local(a, s, own, wr, t) && t > root->Some_0;
            assert forall|c: nat| #[trigger] wmain_cand(a, own, c, wr) implies a.nodes[
                c].ancestors.contains(t) by {
                assert(sw_mcand(a, s, own, wr, c));
            }
            assert(wmain_local(a, own, t, wr));
        }
    }
    // (2)
    if wild_ub(a, own, root, wr) {
        if forall|c: nat| !#[trigger] wmain_cand(a, own, c, wr) {
            assert(!rx(a));
        } else if root is Some && forall|c: nat| #[trigger] wmain_cand(a, own, c, wr) ==> c
            > root->Some_0 {
            assert(!rx(a));
        } else {
            let t = choose|t: nat| #[trigger] wmain_local(a, own, t, wr) && t > root->Some_0;
            if s.contains(t) {
                if rx(a) {
                    assert(a.nodes[0nat].ancestors.contains(t));
                    lemma_ti_pair(a, 0nat, t);
                }
                assert(sw_main_local(a, s, own, wr, t));
            }
        }
    }
    // (3)
    if !wild_ub(a, own, root, wr) {
        assert forall|t: nat| #[trigger] s.contains(t) implies {
            &&& wild_access(a, own, root, wr).1.contains(t) == sw_main_local(a, s, own, wr, t)
            &&& wild_access(a, own, root, wr).2.contains(t) == sw_foreign(a, s, own, root, wr, t)
        } by {
            if wmain_local(a, own, t, wr) {
                if rx(a) {
                    assert(a.nodes[0nat].ancestors.contains(t));
                    lemma_ti_pair(a, 0nat, t);
                }
                assert(sw_main_local(a, s, own, wr, t));
            }
            if sw_main_local(a, s, own, wr, t) {
                assert forall|c: nat| #[trigger] wmain_cand(a, own, c, wr) implies a.nodes[
                    c].ancestors.contains(t) by {
                    assert(sw_mcand(a, s, own, wr, c));
                }
            }
            if wany(a, own, t, wr) {
                let c = choose|c: nat| #[trigger] wcand(a, own, c, wr) && a.nodes[
                    c].ancestors.contains(t);
                if c == 0 {
                    lemma_ti_pair(a, 0nat, t);
                } else {
                    assert(sw_cand(a, s, own, wr, c));
                }
                assert(sw_any(a, s, own, wr, t));
            }
            if sw_any(a, s, own, wr, t) {
                let c = choose|c: nat| #[trigger] sw_cand(a, s, own, wr, c) && a.nodes[
                    c].ancestors.contains(t);
                assert(wany(a, own, t, wr));
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// A5: the frame discipline
// ---------------------------------------------------------------------------------------------

/// A5 (instrumentation). After the end of the protector of `p`, every tag created
/// after `p` and still protected has its own protector end before the next event that is not a
/// protector end. Kani's frames give it: protected tags are the arguments of a call, retagged at
/// its entry; calls nest; the protector ends of one return come one after the other, right
/// before the return, and end every argument of that call. A tag created after `p` and still
/// protected at `p`'s end is an argument of `p`'s call (the calls made after `p`'s entry have
/// returned), so its end is in the same block.
pub open spec fn a5_frames(evs: Seq<TEv>) -> bool {
    forall|i: int, x: nat, m: int|
        #![trigger prot_at(evs, i, x), evs[m]]
        0 <= i < m < evs.len() && evs[i] is EndProt && !(evs[m] is EndProt) && evs[i]->EndProt_0
            < x && prot_at(evs, i, x) ==> exists|j: int| i < j < m && #[trigger] evs[j]
            == TEv::EndProt(x)
}

/// Tag `x` exists and is protected after the first `i` events.
pub open spec fn prot_at(evs: Seq<TEv>, i: int, x: nat) -> bool {
    tree_ok(evs.take(i)) && x < tree_run(evs.take(i))->Ok_0.count && tree_run(evs.take(
        i))->Ok_0.nodes[x].protected
}

/// An access that does not fail changes only permissions and initialization.
pub proof fn lemma_access_place(a: AbsState, p: TPtr, wr: bool)
    requires
        ti(a),
        tree_access(a, p, wr) is Ok,
    ensures
        tree_access(a, p, wr)->Ok_0.count == a.count,
        forall|t: nat| t < a.count ==> same_place(#[trigger] tree_access(a, p, wr)->Ok_0.nodes[t],
            a.nodes[t]),
{
    hide(wild_access);
    match p {
        TPtr::Int => {
            lemma_tree_wild_ok(a, None, wr);
            let w = wild_access(a, ISet::empty(), None, wr);
            lemma_tapply(a, w.1, w.2, wr);
        },
        TPtr::Tag(e) => {
            lemma_main_sets(a, e, e);
            let x = eff(a, e);
            if a.nodes[x].main {
                lemma_tapply(a, local_set(a, x), foreign_set(a, x), wr);
            } else {
                lemma_tree_wild_ok(a, Some(x), wr);
                let r = lowest(a, x);
                let own = tree_set(a, r);
                let w = wild_access(a, own, Some(r), wr);
                let ls = wild_src_sets(a, x, w.1, w.2);
                lemma_tapply(a, ls.0, ls.1, wr);
            }
        },
        TPtr::Unknown => {},
    }
}

/// Protection is only lost: a tag unprotected stays so.
pub proof fn lemma_unprotected_step(a: AbsState, ev: TEv, x: nat)
    requires
        ti(a),
        tree_step(a, ev) is Ok,
        x < a.count,
        !a.nodes[x].protected || ev == TEv::EndProt(x),
    ensures
        x < tree_step(a, ev)->Ok_0.count,
        !tree_step(a, ev)->Ok_0.nodes[x].protected,
{
    hide(tree_access);
    hide(wild_access);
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
                lemma_access_place(a, p, false);
            }
            match p {
                TPtr::Tag(q) => {
                    if q < c.count {
                        lemma_add_node_ti_shape(c, Some(q), g);
                    }
                },
                TPtr::Int => {
                    if !new_is_cell(g) {
                        lemma_add_node_ti_shape(c, None, g);
                    }
                },
                TPtr::Unknown => {},
            }
        },
        TEv::Access(p, w) => lemma_access_place(a, p, w),
        TEv::EndProt(q) => {
            if q < a.count && end_cond(a.nodes[q]) {
                let l = local_set(a, q);
                let f = end_foreign(a, q);
                let k = a.nodes[q].perm == Perm::Active;
                lemma_tapply(a, l, f, k);
            }
        },
        TEv::Dealloc(p) => lemma_access_place(a, p, true),
        TEv::Expose(p) => {
            if p is Tag && p->Tag_0 < a.count {
                lemma_main_sets(a, p->Tag_0, p->Tag_0);
            }
        },
    }
}

/// The consequence of A5 the proof uses: at any event that is not a protector end, a tag created
/// after an earlier ended protector and protected at that end is no longer protected. So a
/// conflict a skipped read end gives it (`theorem_skipped_end`) is gone before any access.
pub proof fn lemma_a5_unprotected(evs: Seq<TEv>, i: int, m: int, x: nat)
    requires
        a5_frames(evs),
        0 <= i < m < evs.len(),
        evs[i] is EndProt,
        !(evs[m] is EndProt),
        tree_ok(evs.take(m)),
        evs[i]->EndProt_0 < x,
        x < tree_run(evs.take(i))->Ok_0.count,
        tree_run(evs.take(i))->Ok_0.nodes[x].protected,
    ensures
        x < tree_run(evs.take(m))->Ok_0.count,
        !tree_run(evs.take(m))->Ok_0.nodes[x].protected,
{
    lemma_tree_take_ok(evs, i, m);
    assert(tree_ok(evs.take(i)));
    assert(prot_at(evs, i, x));
    let j = choose|j: int| i < j < m && #[trigger] evs[j] == TEv::EndProt(x);
    assert(evs[j] == TEv::EndProt(x));
    lemma_tree_take_ok(evs, j, m);
    lemma_tree_take_ok(evs, j + 1, m);
    lemma_count_grows(evs, i, j);
    let aj = tree_run(evs.take(j))->Ok_0;
    assert(evs.take(j + 1).drop_last() =~= evs.take(j));
    assert(evs.take(j + 1).last() == evs[j]);
    lemma_ti_run(evs.take(j));
    lemma_unprotected_step(aj, evs[j], x);
    lemma_stays_unprotected(evs, j + 1, m, x);
}

/// Prefixes of an accepted run are accepted.
pub proof fn lemma_tree_take_ok(evs: Seq<TEv>, i: int, m: int)
    requires
        0 <= i <= m <= evs.len(),
        tree_ok(evs.take(m)),
    ensures
        tree_ok(evs.take(i)),
    decreases m - i,
{
    if i < m {
        let cur = evs.take(m);
        assert(cur.drop_last() =~= evs.take(m - 1));
        lemma_tree_prefix(cur);
        lemma_tree_take_ok(evs, i, m - 1);
    }
}

/// The number of tags only grows along an accepted run.
pub proof fn lemma_count_grows(evs: Seq<TEv>, i: int, m: int)
    requires
        0 <= i <= m <= evs.len(),
        tree_ok(evs.take(m)),
    ensures
        tree_run(evs.take(i))->Ok_0.count <= tree_run(evs.take(m))->Ok_0.count,
    decreases m - i,
{
    if i < m {
        let cur = evs.take(m);
        assert(cur.drop_last() =~= evs.take(m - 1));
        assert(cur.last() == evs[m - 1]);
        lemma_tree_prefix(cur);
        lemma_count_grows(evs, i, m - 1);
        lemma_ti_run(evs.take(m - 1));
        lemma_count_step(tree_run(evs.take(m - 1))->Ok_0, evs[m - 1]);
    }
}

/// A tag unprotected at `j` stays unprotected until `m`.
pub proof fn lemma_stays_unprotected(evs: Seq<TEv>, j: int, m: int, x: nat)
    requires
        0 <= j <= m <= evs.len(),
        tree_ok(evs.take(m)),
        x < tree_run(evs.take(j))->Ok_0.count,
        !tree_run(evs.take(j))->Ok_0.nodes[x].protected,
    ensures
        x < tree_run(evs.take(m))->Ok_0.count,
        !tree_run(evs.take(m))->Ok_0.nodes[x].protected,
    decreases m - j,
{
    if j < m {
        let cur = evs.take(m);
        assert(cur.drop_last() =~= evs.take(m - 1));
        assert(cur.last() == evs[m - 1]);
        lemma_tree_prefix(cur);
        lemma_stays_unprotected(evs, j, m - 1, x);
        lemma_ti_run(evs.take(m - 1));
        lemma_unprotected_step(tree_run(evs.take(m - 1))->Ok_0, evs[m - 1], x);
    }
}

// ---------------------------------------------------------------------------------------------
// Watching `t = w` is watching no `t`
// ---------------------------------------------------------------------------------------------

/// The choice that watches no tag.
pub open spec fn never() -> spec_fn(nat) -> bool {
    |n: nat| false
}

/// The monitor that watches `y` as both `w` and `t` (`d1`) and the one that watches `y` as `w`
/// and no `t` (`d2`): the same `w`, the same bits for `w` and the wildcard trees.
pub open spec fn tw_rel(d1: WDrv, d2: WDrv, y: nat) -> bool {
    &&& d1.m.w == d2.m.w
    &&& d1.m.w_main == d2.m.w_main
    &&& d1.m.w_under_t == d2.m.w_under_t
    &&& !d1.m.w_under_t
    &&& d1.m.exposed == d2.m.exposed
    &&& d1.wtag == d2.wtag
    &&& d2.ttag is None && d2.m.t is NotYet
    &&& d1.bits.len() == d2.bits.len()
    &&& forall|i: int|
        0 <= i < d1.bits.len() ==> (#[trigger] d1.bits[i]).w == d2.bits[i].w && d1.bits[i].wild
            == d2.bits[i].wild && !d2.bits[i].t
    &&& d1.ttag is Some ==> d1.ttag == Some(y) && d1.wtag == Some(y)
    &&& d1.ttag is None ==> d1.m.t is NotYet
    &&& d1.wtag is None ==> d1.ttag is None
    &&& d1.wtag is Some ==> d1.wtag == Some(y)
    &&& d1.wtag is Some ==> d1.wtag->Some_0 < d1.bits.len() && d1.bits[d1.wtag->Some_0 as int].w
}

pub proof fn lemma_tw_access(m1: WMon, m2: WMon, p1: WPtr, p2: WPtr, wr: bool)
    requires
        m1.w == m2.w,
        m1.exposed == m2.exposed,
        m2.t is NotYet,
        p1 is Bits == p2 is Bits,
        p1 is Int == p2 is Int,
        p1 is Bits ==> p1->Bits_0.w == p2->Bits_0.w && p1->Bits_0.wild == p2->Bits_0.wild,
    ensures
        (wm_access(m1, p1, wr) is Ub) == (wm_access(m2, p2, wr) is Ub),
        (wm_access(m1, p1, wr) is Ok) == (wm_access(m2, p2, wr) is Ok),
        wm_access(m1, p1, wr) is Ok ==> wm_access(m1, p1, wr)->Ok_0.w == wm_access(m2, p2,
            wr)->Ok_0.w && wm_access(m2, p2, wr)->Ok_0.t is NotYet && wm_access(m1, p1,
            wr)->Ok_0.exposed == m1.exposed && wm_access(m2, p2, wr)->Ok_0.exposed == m2.exposed
            && wm_access(m1, p1, wr)->Ok_0.w_main == m1.w_main && wm_access(m2, p2,
            wr)->Ok_0.w_main == m2.w_main && wm_access(m1, p1, wr)->Ok_0.w_under_t == m1.w_under_t
            && wm_access(m2, p2, wr)->Ok_0.w_under_t == m2.w_under_t && (wm_access(m1, p1,
            wr)->Ok_0.t is NotYet) == (m1.t is NotYet) && (wm_access(m1, p1,
            wr)->Ok_0.t is Open) == (m1.t is Open),
{
}

/// The premises and conclusions of the `t = w` step.
pub open spec fn tw_pre(y: nat, a: AbsState, d1: WDrv, d2: WDrv) -> bool {
    ti(a) && rel(a, d1) && tw_rel(d1, d2, y)
}

pub open spec fn tw_post(y: nat, d1: WDrv, d2: WDrv, ev: TEv) -> bool {
    &&& drv_step(fixed(y), fixed(y), d1, ev) is Ub ==> drv_step(fixed(y), never(), d2, ev) is Ub
    &&& drv_step(fixed(y), fixed(y), d1, ev) is Ok ==> drv_step(fixed(y), never(), d2, ev) is Ok
        && tw_rel(drv_step(fixed(y), fixed(y), d1, ev)->Ok_0, drv_step(fixed(y), never(), d2,
        ev)->Ok_0, y)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_tw_retag(y: nat, a: AbsState, d1: WDrv, d2: WDrv, p: TPtr, g: Retag)
    requires
        tw_pre(y, a, d1, d2),
    ensures
        tw_post(y, d1, d2, TEv::Retag(p, g)),
{
    let ev = TEv::Retag(p, g);
    let pw = fixed(y);
    let pt1 = fixed(y);
    let pt2 = never();
    lemma_drv_retag(pw, pt1, d1, p, g);
    lemma_drv_retag(pw, pt2, d2, p, g);
    lemma_rel_basic(a, d1);
    let n = d1.bits.len();
    let rd = g.covers && !new_is_cell(g);
    if p is Tag && p->Tag_0 < n {
        let e = p->Tag_0 as int;
        assert(d1.bits[e].w == d2.bits[e].w && d1.bits[e].wild == d2.bits[e].wild && !d2.bits[e].t);
    }
    lemma_tw_access(d1.m, d2.m, wptr(d1, p), wptr(d2, p), false);
    let e1 = if rd {
        WDrv { m: wm_access(d1.m, wptr(d1, p), false)->Ok_0, ..d1 }
    } else {
        d1
    };
    let e2 = if rd {
        WDrv { m: wm_access(d2.m, wptr(d2, p), false)->Ok_0, ..d2 }
    } else {
        d2
    };
    if drv_step(pw, pt1, d1, ev) is Ok {
        assert(drv_step(pw, pt2, d2, ev) is Ok);
        let f1 = drv_new(pw(n), pt1(n), e1, p, g);
        let f2 = drv_new(pw(n), pt2(n), e2, p, g);
        assert(drv_step(pw, pt1, d1, ev)->Ok_0 == f1);
        assert(drv_step(pw, pt2, d2, ev)->Ok_0 == f2);
        if n == y {
            assert(d1.wtag is None);
            assert(e1.m.w is None);
            assert(d1.ttag is None);
            assert(e1.m.t is NotYet);
        }
        if wptr(e1, p) is Bits {
            assert(wptr(e2, p) is Bits);
            assert(f1.bits.len() == n + 1 && f2.bits.len() == n + 1);
            assert(f1.bits[n as int].w == f2.bits[n as int].w);
            assert(f1.bits[n as int].wild == f2.bits[n as int].wild);
            assert(!f2.bits[n as int].t);
            assert forall|i: int| 0 <= i < f1.bits.len() implies (#[trigger] f1.bits[i]).w
                == f2.bits[i].w && f1.bits[i].wild == f2.bits[i].wild && !f2.bits[i].t by {
                if i < n {
                    assert(f1.bits[i] == d1.bits[i] && f2.bits[i] == d2.bits[i]);
                }
            }
            if d1.wtag is Some {
                assert(f1.bits[d1.wtag->Some_0 as int] == d1.bits[d1.wtag->Some_0 as int]);
            }
        } else {
            assert(wptr(e2, p) is Unknown || wptr(e2, p) is Int);
        }
        assert(f1.m.w == f2.m.w);
        assert(f1.m.w_main == f2.m.w_main);
        assert(f1.m.w_under_t == f2.m.w_under_t);
        assert(!f1.m.w_under_t);
        assert(f1.m.exposed == f2.m.exposed);
        assert(f1.wtag == f2.wtag);
        assert(f2.ttag is None && f2.m.t is NotYet);
        assert(f1.bits.len() == f2.bits.len());
        assert(f1.ttag is Some ==> f1.ttag == Some(y) && f1.wtag == Some(y));
        assert(f1.ttag is None ==> f1.m.t is NotYet);
        assert(f1.wtag is None ==> f1.ttag is None);
        assert(f1.wtag is Some ==> f1.wtag == Some(y));
        assert(f1.wtag is Some ==> f1.wtag->Some_0 < f1.bits.len() && f1.bits[f1.wtag->Some_0 as int].w);
        assert(tw_bits(f1, f2)) by {
            assert forall|i: int| 0 <= i < f1.bits.len() implies #[trigger] tw_bit(f1, f2, i) by {
                if i < n {
                    assert(f1.bits[i] == d1.bits[i] && f2.bits[i] == d2.bits[i]);
                    assert(tw_bit(d1, d2, i));
                } else {
                    assert(f1.bits[n as int].w == f2.bits[n as int].w);
                }
            }
        }
        lemma_tw_rel_intro(f1, f2, y);
    }
}

/// Bit `i` of the two runs.
pub open spec fn tw_bit(d1: WDrv, d2: WDrv, i: int) -> bool {
    d1.bits[i].w == d2.bits[i].w && d1.bits[i].wild == d2.bits[i].wild && !d2.bits[i].t
}

pub open spec fn tw_bits(d1: WDrv, d2: WDrv) -> bool {
    forall|i: int| 0 <= i < d1.bits.len() ==> #[trigger] tw_bit(d1, d2, i)
}

/// `tw_rel` from its parts.
pub proof fn lemma_tw_rel_intro(d1: WDrv, d2: WDrv, y: nat)
    requires
        d1.m.w == d2.m.w,
        d1.m.w_main == d2.m.w_main,
        d1.m.w_under_t == d2.m.w_under_t,
        !d1.m.w_under_t,
        d1.m.exposed == d2.m.exposed,
        d1.wtag == d2.wtag,
        d2.ttag is None && d2.m.t is NotYet,
        d1.bits.len() == d2.bits.len(),
        tw_bits(d1, d2),
        d1.ttag is Some ==> d1.ttag == Some(y) && d1.wtag == Some(y),
        d1.ttag is None ==> d1.m.t is NotYet,
        d1.wtag is None ==> d1.ttag is None,
        d1.wtag is Some ==> d1.wtag == Some(y),
        d1.wtag is Some ==> d1.wtag->Some_0 < d1.bits.len() && d1.bits[d1.wtag->Some_0 as int].w,
    ensures
        tw_rel(d1, d2, y),
{
    assert forall|i: int| 0 <= i < d1.bits.len() implies (#[trigger] d1.bits[i]).w == d2.bits[i].w
        && d1.bits[i].wild == d2.bits[i].wild && !d2.bits[i].t by {
        assert(tw_bit(d1, d2, i));
    }
}

pub proof fn lemma_tw_end(y: nat, a: AbsState, d1: WDrv, d2: WDrv, t: nat)
    requires
        tw_pre(y, a, d1, d2),
    ensures
        tw_post(y, d1, d2, TEv::EndProt(t)),
{
    let ev = TEv::EndProt(t);
    if t < d1.bits.len() {
        let b1 = d1.bits[t as int];
        let b2 = d2.bits[t as int];
        let iw = d1.wtag == Some(t);
        let it = d1.ttag == Some(t);
        assert((d2.wtag == Some(t)) == iw);
        assert(!(d2.ttag == Some(t)));
        let o2 = wm_end_access(d2.m, b2, false);
        assert(o2 == WOut::Ok(d2.m));
        let o1 = wm_end_access(d1.m, b1, it);
        if it && d1.m.t is Open && !(d1.m.t->Open_0 is Nothing) && d1.m.t->Open_1 {
            // The end of `y`'s own protector: a local access to `y` of its kind, which does not
            // change it.
            assert(t == y && iw);
            reveal(rel);
            reveal(ti);
            let ny = of_node(a.nodes[y]);
            assert(node_ok(a.nodes[y]));
            lemma_summ_end(d1.m.t->Open_0, ny);
            lemma_end_self_noop(ny);
            lemma_dmg_local_noop(d1.m.w->Some_0, ny, d1.m.t->Open_0 is Written);
            assert(b1.w);
            assert(!d1.m.w_under_t);
            assert(o1 == WOut::Ok(d1.m));
        } else {
            assert(it && d1.m.t is Open && !(d1.m.t->Open_0 is Nothing) ==> o1 is Unsup);
            assert(!(it && d1.m.t is Open && !(d1.m.t->Open_0 is Nothing)) ==> o1 == WOut::Ok(
                d1.m));
        }
        if o1 is Ok {
            let m1 = wm_unprot(d1.m, iw, it);
            let m2 = wm_unprot(d2.m, iw, false);
            assert(drv_step(fixed(y), fixed(y), d1, ev) == DOut::Ok(WDrv { m: m1, ..d1 }));
            assert(drv_step(fixed(y), never(), d2, ev) == DOut::Ok(WDrv { m: m2, ..d2 }));
            assert(m1.w == m2.w);
            assert(tw_rel(WDrv { m: m1, ..d1 }, WDrv { m: m2, ..d2 }, y));
        }
    }
}

pub proof fn lemma_tw_acc(y: nat, a: AbsState, d1: WDrv, d2: WDrv, ev: TEv)
    requires
        tw_pre(y, a, d1, d2),
        ev is Access || ev is Dealloc,
    ensures
        tw_post(y, d1, d2, ev),
{
    let p = if ev is Access { ev->Access_0 } else { ev->Dealloc_0 };
    let wr = if ev is Access { ev->Access_1 } else { true };
    if p is Tag && p->Tag_0 < d1.bits.len() {
        let e = p->Tag_0 as int;
        assert(d1.bits[e].w == d2.bits[e].w && d1.bits[e].wild == d2.bits[e].wild);
    }
    lemma_tw_access(d1.m, d2.m, wptr(d1, p), wptr(d2, p), wr);
    let o1 = wm_access(d1.m, wptr(d1, p), wr);
    let o2 = wm_access(d2.m, wptr(d2, p), wr);
    if o1 is Ok {
        let f1 = WDrv { m: o1->Ok_0, ..d1 };
        let f2 = WDrv { m: o2->Ok_0, ..d2 };
        assert(f1.bits == d1.bits && f2.bits == d2.bits);
        assert(f1.wtag == d1.wtag && f1.ttag == d1.ttag && f2.wtag == d2.wtag && f2.ttag == d2.ttag);
        assert(f1.m.w == f2.m.w && f1.m.w_main == f2.m.w_main && f1.m.w_under_t == f2.m.w_under_t);
        assert(f1.m.exposed == f2.m.exposed);
        assert(f2.m.t is NotYet);
        assert(d1.ttag is None ==> f1.m.t is NotYet);
        assert(tw_rel(f1, f2, y));
    }
}

pub proof fn lemma_tw_expose(y: nat, a: AbsState, d1: WDrv, d2: WDrv, p: TPtr)
    requires
        tw_pre(y, a, d1, d2),
    ensures
        tw_post(y, d1, d2, TEv::Expose(p)),
{
    let f1 = WDrv { m: wm_expose(d1.m, wptr(d1, p)), ..d1 };
    let f2 = WDrv { m: wm_expose(d2.m, wptr(d2, p)), ..d2 };
    assert(wptr(d1, p) is Int == wptr(d2, p) is Int);
    assert(tw_rel(f1, f2, y));
}

/// One event, on a prefix the tree accepts: the monitor without `t` rejects what the monitor
/// with `t = y` rejects as undefined behavior, and accepts what it accepts.
pub proof fn lemma_tw_step(y: nat, a: AbsState, d1: WDrv, d2: WDrv, ev: TEv)
    requires
        ti(a),
        rel(a, d1),
        tw_rel(d1, d2, y),
    ensures
        tw_post(y, d1, d2, ev),
{
    assert(tw_pre(y, a, d1, d2));
    match ev {
        TEv::Access(..) => lemma_tw_acc(y, a, d1, d2, ev),
        TEv::Dealloc(..) => lemma_tw_acc(y, a, d1, d2, ev),
        TEv::Expose(p) => lemma_tw_expose(y, a, d1, d2, p),
        TEv::Retag(p, g) => lemma_tw_retag(y, a, d1, d2, p, g),
        TEv::EndProt(t) => lemma_tw_end(y, a, d1, d2, t),
    }
}

/// The run, on a prefix the tree accepts.
pub proof fn lemma_tw_run(y: nat, evs: Seq<TEv>)
    requires
        tree_ok(evs),
        drv_ok(fixed(y), fixed(y), evs),
    ensures
        drv_ok(fixed(y), never(), evs),
        tw_rel(drv_run(fixed(y), fixed(y), evs)->Ok_0, drv_run(fixed(y), never(), evs)->Ok_0, y),
    decreases evs.len(),
{
    if evs.len() == 0 {
        let d1 = drv_init(fixed(y), fixed(y));
        let d2 = drv_init(fixed(y), never());
        assert(tw_rel(d1, d2, y));
    } else {
        let pre = evs.drop_last();
        lemma_tree_prefix(evs);
        lemma_drv_prefix(fixed(y), fixed(y), evs);
        lemma_tw_run(y, pre);
        lemma_sim_run(fixed(y), fixed(y), pre);
        let a = tree_run(pre)->Ok_0;
        let d1 = drv_run(fixed(y), fixed(y), pre)->Ok_0;
        let d2 = drv_run(fixed(y), never(), pre)->Ok_0;
        lemma_tw_step(y, a, d1, d2, evs.last());
    }
}

/// Theorem 12 (watching `t = w` is watching no `t`). On a prefix the tree accepts and the
/// monitor with `w = t = y` accepts, if that monitor rejects the next event as undefined
/// behavior, so does the monitor that watches `y` as `w` and no `t`. This is the choice the
/// code can make (one slot per retag): the witnesses of theorem 2 with `t = w` (no protector
/// end changed `w`, or the deallocation of a strongly protected `w`) are realized with `T`
/// empty.
pub proof fn theorem_tw(y: nat, evs: Seq<TEv>)
    requires
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        drv_ok(fixed(y), fixed(y), evs.drop_last()),
        drv_run(fixed(y), fixed(y), evs) is Ub,
    ensures
        drv_run(fixed(y), never(), evs) is Ub,
{
    let pre = evs.drop_last();
    lemma_tw_run(y, pre);
    lemma_sim_run(fixed(y), fixed(y), pre);
    let a = tree_run(pre)->Ok_0;
    let d1 = drv_run(fixed(y), fixed(y), pre)->Ok_0;
    let d2 = drv_run(fixed(y), never(), pre)->Ok_0;
    lemma_tw_step(y, a, d1, d2, evs.last());
}

} // verus!
