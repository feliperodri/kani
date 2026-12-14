// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Part E, phase 2: the permission of every slot against
//! its tag's node, in runs with pointers created from integers, for the `KState` spec with
//! the wildcard-read rule.
//!
//! A slot's node is its tag's, except in three ways, each recorded:
//! - `maybe_disabled` in the allocation's tree: the tree's tag may be Disabled while not
//!   initialized (a skipped write end, recorded by the skipped-end flags);
//! - `maybe_disabled` in a wildcard tree: the tree's tag may be more damaged (`dmg_le`; a skipped
//!   end, kept over reads by the wildcard-read rule);
//! - a pending conflict (`pend`): between the protector ends of one return, a protected Reserved
//!   slot of the allocation's tree that a skipped read end made conflicted, until its own end.
//!
//! This file has the per-slot steps (`xsr`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, cand_fn, unprotect_fn, slot_empty_fn, WATCHED_OK,
    WATCHED_EXPOSED_TAG, WATCHED_UNKNOWN_TAG, WATCHED_OTHER_TAG, WATCHED_NOT_EXPOSED,
    WATCHED_UNKNOWN_WILDCARD, WATCHED_UNKNOWN_MANY_EXPOSED, WATCHED_UNKNOWN_EXPOSED,
    WATCHED_UNKNOWN, WATCHED_PROTECTED_DEALLOC,
};
use crate::watched_compose::{
    slot_perm, slot_node, slot_ok, kind_of, lemma_slot_check, lemma_slot_step, lemma_slot_keep,
    lemma_slot_unprotect, lemma_slot_none, lemma_slot_fill, g_interior,
};
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kwild::*;
use crate::watched_kcompose::{lemma_kapply_shape, kpick, lemma_m6_bit6, lemma_kend_parts};

verus! {

// =============================================================================================
// One slot
// =============================================================================================

/// The node the tree has for slot `x`, if its conflict is pending.
pub open spec fn xcnode(x: WatchedSlot, pend: bool) -> WNode {
    if pend {
        WNode { perm: Perm::Reserved { conflicted: true, interior: false }, ..slot_node(x) }
    } else {
        slot_node(x)
    }
}

/// Equal, or the tree's node is Disabled and not initialized.
pub open spec fn xdis(c: WNode, n: WNode) -> bool {
    ||| c == n
    ||| n.perm == Perm::Disabled && !n.initialized && (WNode { perm: Perm::Disabled, ..c }) == n
}

/// Slot `x` against its tag's node `n` (`main`: the tag is in the allocation's tree).
pub open spec fn xsr(x: WatchedSlot, n: WNode, main: bool, pend: bool) -> bool {
    let c = xcnode(x, pend);
    &&& slot_ok(x)
    &&& wn_ok(n)
    &&& !n.cell
    &&& pend ==> main && x.protected && slot_perm(x) == (Perm::Reserved {
        conflicted: false,
        interior: false,
    })
    &&& if x.maybe_disabled {
        if main {
            xdis(c, n)
        } else {
            dmg_le(c, n)
        }
    } else {
        c == n
    }
}

/// The slot's check accepts every access its tag's node accepts.
pub proof fn lemma_xsr_check(x: WatchedSlot, n: WNode, main: bool, l: bool, f: bool, wr: bool)
    requires
        xsr(x, n, main, false),
        !(l && f),
        kstep(n, kind_of(l, f), wr) is Some,
    ensures
        check_fn(x, l, f, wr) == WATCHED_OK,
        kstep(slot_node(x), kind_of(l, f), wr) is Some,
{
    let k = kind_of(l, f);
    let c = slot_node(x);
    if x.maybe_disabled && !main {
        match k {
            K::L => lemma_dmg_local(c, n, wr),
            K::F => lemma_dmg_foreign(c, n, wr),
            K::N => {},
        }
    } else if x.maybe_disabled && c != n {
        assert(n.perm == Perm::Disabled && !n.initialized);
        assert(!l);
    }
    lemma_slot_check(x, l, f, wr);
}

/// An access the tree accepts keeps the relation (no conflict pending): the slot steps as its
/// tag, its `maybe_disabled` follows `watched_slot_step` and the wildcard-read rule (`keep`, for
/// a read through the slot's own wildcard tree).
pub proof fn lemma_xsr_access(x: WatchedSlot, n: WNode, main: bool, l: bool, f: bool, wr: bool,
    keep: bool)
    requires
        xsr(x, n, main, false),
        !(l && f),
        kstep(n, kind_of(l, f), wr) is Some,
        keep == (!main && l && !wr && x.maybe_disabled && (x.active || x.protected)),
    ensures
        check_fn(x, l, f, wr) == WATCHED_OK,
        xsr(kkeep_slot(step_fn(x, l, f, wr), keep), kstep(n, kind_of(l, f), wr)->Some_0, main,
            false),
{
    let k = kind_of(l, f);
    let c = slot_node(x);
    let n2 = kstep(n, k, wr)->Some_0;
    let x2 = step_fn(x, l, f, wr);
    let y = kkeep_slot(x2, keep);
    lemma_xsr_check(x, n, main, l, f, wr);
    lemma_slot_step(x, l, f, wr);
    assert(slot_node(y) == slot_node(x2));
    let c2 = slot_node(x2);
    assert(kstep(c, k, wr) == Some(c2));
    match k {
        K::L => lemma_ok_local(n, wr),
        K::F => lemma_ok_foreign(n, wr),
        K::N => {},
    }
    if !x.maybe_disabled {
        assert(c == n);
        assert(c2 == n2);
    } else if main {
        if c == n {
            assert(c2 == n2);
        } else {
            assert(n.perm == Perm::Disabled && !n.initialized);
            assert(!l);
            if f {
                assert(n2 == n);
            }
        }
    } else {
        match k {
            K::L => lemma_dmg_local(c, n, wr),
            K::F => lemma_dmg_foreign(c, n, wr),
            K::N => {},
        }
        assert(dmg_le(c2, n2));
        if !y.maybe_disabled {
            let disabled = wr && f && x.valid && !(x.interior && !x.active);
            if disabled {
                assert(c2.perm == Perm::Disabled);
            } else {
                assert(l);
                assert(c == n);
            }
        }
    }
}

/// An access the tree accepts, to a slot whose conflict is pending: a foreign access makes the
/// code's slot conflicted too (or Disabled, as the tree's), a local read leaves it pending.
pub proof fn lemma_xsr_access_pend(x: WatchedSlot, n: WNode, main: bool, l: bool, f: bool,
    wr: bool)
    requires
        xsr(x, n, main, true),
        !(l && f),
        kstep(n, kind_of(l, f), wr) is Some,
    ensures
        check_fn(x, l, f, wr) == WATCHED_OK,
        xsr(step_fn(x, l, f, wr), kstep(n, kind_of(l, f), wr)->Some_0, main, !f && !(l && wr)),
        !f && !(l && wr) ==> !l || !wr,
{
    let k = kind_of(l, f);
    let c = xcnode(x, true);
    let n2 = kstep(n, k, wr)->Some_0;
    let x2 = step_fn(x, l, f, wr);
    lemma_slot_check(x, l, f, wr);
    match k {
        K::L => lemma_ok_local(n, wr),
        K::F => lemma_ok_foreign(n, wr),
        K::N => {},
    }
    if c == n {
        assert(n.perm == (Perm::Reserved { conflicted: true, interior: false }));
        assert(n.protected);
        if l {
            assert(!wr);
        }
    } else {
        assert(x.maybe_disabled);
        assert(n.perm == Perm::Disabled && !n.initialized);
        assert(!l);
    }
    lemma_slot_step(x, l, f, wr);
}

/// The skipped protector end of another tag, for one slot: the tree's node `n` becomes `n2` by
/// its end access, the code only updates `maybe_disabled` (`kskip_slot`). The change is one of
/// those theorem 10 allows (or anything, for a slot of a wildcard tree, whose flag `wild` is
/// set); a disabling needs the skipped-end flags (`ok5`), a new conflict starts pending.
pub proof fn lemma_xsr_skip(x: WatchedSlot, n: WNode, n2: WNode, main: bool, pend: bool,
    skipped: bool, above: bool, wild: bool, ok5: bool)
    requires
        xsr(x, n, main, pend),
        x.chosen,
        wn_ok(n2),
        !n2.cell,
        wild == !main,
        n2.protected == n.protected && n2.strong == n.strong && n2.initialized == n.initialized,
        main ==> ({
            ||| n2 == n
            ||| n2.perm == Perm::Disabled && !n.initialized && n.perm != Perm::Disabled && !res_im(
                n.perm) && skipped && !above && ok5
            ||| n.protected && (n.perm matches Perm::Reserved { conflicted: false, .. }) && (
            n2.perm matches Perm::Reserved { conflicted: true, .. }) && (n2.perm == (Perm::Reserved {
                conflicted: true,
                interior: false,
            }))
        }),
        !main ==> n2 == n || (skipped && dmg_le(n, n2) && (n.perm == Perm::Disabled || res_im(
            n.perm) ==> n2 == n)),
        ok5 ==> x.since_write && x.after_write,
    ensures
        ({
            let y = kskip_slot(x, skipped, above, wild);
            let pend2 = pend || (main && n2 != n && (n2.perm matches Perm::Reserved { .. }));
            &&& xsr(y, n2, main, pend2)
            &&& slot_node(y) == slot_node(x)
            &&& y == (WatchedSlot { maybe_disabled: y.maybe_disabled, ..x })
        }),
{
    let y = kskip_slot(x, skipped, above, wild);
    let pend2 = pend || (main && n2 != n && (n2.perm matches Perm::Reserved { .. }));
    let c = xcnode(x, pend);
    let c2 = xcnode(y, pend2);
    assert(slot_node(y) == slot_node(x));
    if main {
        if n2 == n {
            assert(pend2 == pend);
        } else if n2.perm == Perm::Disabled {
            // A disabling: the slot was as its tag (Disabled tags stay so), the skipped-end flags
            // record it.
            assert(!pend2 || pend);
            if x.maybe_disabled && c != n {
                assert(n.perm == Perm::Disabled);
            }
            if pend {
                assert(c.perm == (Perm::Reserved { conflicted: true, interior: false }));
            }
            assert(c == n || (x.maybe_disabled && xdis(c, n)));
            assert(x.valid && !(x.interior && !x.active));
            assert(y.maybe_disabled);
            assert(xdis(c2, n2));
        } else {
            // A new conflict.
            assert(pend2);
            if pend {
                assert(c.perm == (Perm::Reserved { conflicted: true, interior: false }));
                assert(false);
            }
            assert(c == n || (x.maybe_disabled && xdis(c, n)));
            if x.maybe_disabled && c != n {
                assert(n.perm == Perm::Disabled);
                assert(false);
            }
            assert(c == n);
            assert(x.protected && slot_perm(x) == (Perm::Reserved { conflicted: false, interior: false }));
            assert(c2 == n2);
        }
    } else {
        assert(!pend);
        if n2 != n {
            if x.maybe_disabled {
                lemma_dmg_trans(c, n, n2);
            } else {
                assert(c == n);
                assert(x.valid && !(x.interior && !x.active)) by {
                    if !x.valid {
                        assert(n.perm == Perm::Disabled);
                    }
                    if x.interior && !x.active {
                        assert(res_im(n.perm));
                    }
                }
                assert(y.maybe_disabled);
            }
        }
    }
}

/// `dmg_le` is transitive.
pub proof fn lemma_dmg_trans(r: WNode, s: WNode, t: WNode)
    requires
        dmg_le(r, s),
        dmg_le(s, t),
        wn_ok(s),
        wn_ok(t),
    ensures
        dmg_le(r, t),
{
}

/// The end of the slot's own protector: both unprotect, a pending conflict ends.
pub proof fn lemma_xsr_unprotect(x: WatchedSlot, n: WNode, main: bool, pend: bool)
    requires
        xsr(x, n, main, pend),
    ensures
        xsr(unprotect_fn(x, true), w_unprotect(n), main, false),
{
    lemma_slot_unprotect(x);
    lemma_ok_unprotect(n);
    let c = xcnode(x, pend);
    if x.maybe_disabled && !main {
        if pend {
            assert(false);
        }
        lemma_dmg_unprotect(c, n);
    }
}

// =============================================================================================
// Fact 3 of the tree semantics
// =============================================================================================

/// Fact 3: in the allocation's tree, a protected Reserved tag that is not conflicted is younger
/// than every protected initialized tag unrelated to it. (The access that initialized the older
/// tag was foreign to it while it was protected, and made it conflicted.) So a skipped read end
/// can only make conflicted a tag created after the ended tag, which A5 then ends in the same
/// return.
pub open spec fn fact3(a: AbsState) -> bool {
    forall|q: nat, x: nat|
        #![trigger mtag(a, q), mtag(a, x)]
        mtag(a, q) && mtag(a, x) && unrel(a, q, x) && a.nodes[q].protected
            && a.nodes[q].initialized && a.nodes[x].protected && (a.nodes[x].perm matches Perm::Reserved {
            conflicted: false,
            ..
        }) ==> q < x
}

pub open spec fn resv0(n: Perm) -> bool {
    n matches Perm::Reserved { conflicted: false, .. }
}

/// An unconflicted Reserved comes from one; a foreign access to a protected one ends it.
pub proof fn lemma_kstep_resv(n: WNode, k: K, wr: bool)
    requires
        wn_ok(n),
        kstep(n, k, wr) is Some,
    ensures
        resv0(kstep(n, k, wr)->Some_0.perm) ==> resv0(n.perm),
        k is F && n.protected && resv0(n.perm) ==> !resv0(kstep(n, k, wr)->Some_0.perm),
        k is F ==> kstep(n, k, wr)->Some_0.initialized == n.initialized,
        k is N ==> kstep(n, k, wr)->Some_0 == n,
        kstep(n, k, wr)->Some_0.protected == n.protected,
{
}

/// An access that separates unrelated tags keeps fact 3.
pub proof fn lemma_fact3_apply(a: AbsState, l: ISet<nat>, f: ISet<nat>, wr: bool)
    requires
        ti(a),
        fact3(a),
        sep_sets(a, l, f),
        tapply(a, l, f, wr) is Some,
    ensures
        fact3(tapply(a, l, f, wr)->Some_0),
{
    lemma_tapply(a, l, f, wr);
    let b = tapply(a, l, f, wr)->Some_0;
    assert forall|q: nat, x: nat|
        #![trigger mtag(b, q), mtag(b, x)]
        mtag(b, q) && mtag(b, x) && unrel(b, q, x) && b.nodes[q].protected
            && b.nodes[q].initialized && b.nodes[x].protected && resv0(b.nodes[x].perm) implies q
        < x by {
        assert(same_place(b.nodes[q], a.nodes[q]) && same_place(b.nodes[x], a.nodes[x]));
        assert(mtag(a, q) && mtag(a, x) && unrel(a, q, x));
        reveal(ti);
        assert(node_ok(a.nodes[q]) && node_ok(a.nodes[x]));
        let kq = kof(l, f, q);
        let kx = kof(l, f, x);
        assert(apply_step(a, l, f, q, wr) is Some && apply_step(a, l, f, x, wr) is Some);
        lemma_apply_step(a, l, f, q, wr);
        lemma_apply_step(a, l, f, x, wr);
        lemma_kstep_resv(of_node(a.nodes[q]), kq, wr);
        lemma_kstep_resv(of_node(a.nodes[x]), kx, wr);
        lemma_kstep_facts(of_node(a.nodes[q]), kq, wr);
        assert(resv0(a.nodes[x].perm));
        if !a.nodes[q].initialized {
            assert(kq is L);
            assert(kx is F);
        }
    }
}

/// A protector's end unprotects its tag: fact 3 stays.
pub proof fn lemma_fact3_unprotect(b: AbsState, q: nat)
    requires
        fact3(b),
        q < b.count,
    ensures
        fact3(set_node(b, q, unprotect(b.nodes[q]))),
{
    let c = set_node(b, q, unprotect(b.nodes[q]));
    assert forall|t: nat| #[trigger] mtag(c, t) == mtag(b, t) by {}
    assert forall|pp: nat, x: nat|
        #![trigger mtag(c, pp), mtag(c, x)]
        mtag(c, pp) && mtag(c, x) && unrel(c, pp, x) && c.nodes[pp].protected
            && c.nodes[pp].initialized && c.nodes[x].protected && resv0(c.nodes[x].perm) implies pp
        < x by {
        assert(mtag(b, pp) && mtag(b, x) && unrel(b, pp, x));
    }
}

/// An access the tree accepts keeps fact 3.
pub proof fn lemma_fact3_access(a: AbsState, p: TPtr, wr: bool)
    requires
        ti(a),
        fact3(a),
        tree_access(a, p, wr) is Ok,
    ensures
        fact3(tree_access(a, p, wr)->Ok_0),
{
    hide(wild_access);
    match p {
        TPtr::Int => {
            lemma_tree_wild_ok(a, None, wr);
            let w = wild_access(a, ISet::empty(), None, wr);
            lemma_sep_wild(a, ISet::empty(), None, wr, w.1, w.2);
            lemma_fact3_apply(a, w.1, w.2, wr);
        },
        TPtr::Tag(e) => {
            lemma_main_sets(a, e, e);
            if a.nodes[eff(a, e)].main {
                lemma_sep_main(a, e);
                lemma_fact3_apply(a, local_set(a, eff(a, e)), foreign_set(a, eff(a, e)), wr);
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
                lemma_fact3_apply(a, ls.0, ls.1, wr);
            }
        },
        TPtr::Unknown => {},
    }
}

/// After the read of a retag through a tag `q` of the allocation's tree, no protected tag
/// outside `q`'s ancestors is an unconflicted Reserved.
pub proof fn lemma_read_conflicts(a: AbsState, q: nat)
    requires
        ti(a),
        q < a.count,
        a.nodes[eff(a, q)].main,
        tree_access(a, TPtr::Tag(q), false) is Ok,
    ensures
        ({
            let b = tree_access(a, TPtr::Tag(q), false)->Ok_0;
            forall|t: nat| #[trigger] mtag(b, t) && !b.nodes[q].ancestors.contains(t)
                && b.nodes[t].protected ==> !resv0(b.nodes[t].perm)
        }),
{
    lemma_main_sets(a, q, q);
    let l = local_set(a, eff(a, q));
    let f = foreign_set(a, eff(a, q));
    lemma_tapply(a, l, f, false);
    let b = tapply(a, l, f, false)->Some_0;
    assert(same_place(b.nodes[q], a.nodes[q]));
    assert forall|t: nat| #[trigger] mtag(b, t) && !b.nodes[q].ancestors.contains(t)
        && b.nodes[t].protected implies !resv0(b.nodes[t].perm) by {
        assert(same_place(b.nodes[t], a.nodes[t]));
        lemma_main_sets(a, q, t);
        assert(f.contains(t) && !l.contains(t));
        assert(apply_step(a, l, f, t, false) is Some);
        lemma_apply_step(a, l, f, t, false);
        reveal(ti);
        assert(node_ok(a.nodes[t]));
        lemma_kstep_resv(of_node(a.nodes[t]), K::F, false);
    }
}

/// A retag the tree accepts keeps fact 3: the new tag is the youngest, and if it is
/// initialized, its read made every protected tag outside its parent's ancestors conflicted.
pub proof fn lemma_fact3_retag(a: AbsState, p: TPtr, g: Retag)
    requires
        ti(a),
        fact3(a),
        tree_retag(a, p, g) is Ok,
    ensures
        fact3(tree_retag(a, p, g)->Ok_0),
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
        lemma_fact3_access(a, p, false);
    }
    match p {
        TPtr::Tag(q) => {
            if q < b.count {
                lemma_add_node_ti_shape(b, Some(q), g);
                let n = b.count;
                let c = add_node(b, new_node(b, Some(q), n, g));
                if rd && a.nodes[eff(a, q)].main {
                    lemma_read_conflicts(a, q);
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
                        && c.nodes[pp].initialized && c.nodes[x].protected && resv0(
                        c.nodes[x].perm) implies pp < x by {
                    if pp < n && x < n {
                        assert(mtag(b, pp) && mtag(b, x) && unrel(b, pp, x));
                    } else if pp == n && x < n {
                        assert(!b.nodes[q].ancestors.contains(x));
                        assert(mtag(b, x));
                        assert(rd);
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
                        && c.nodes[pp].initialized && c.nodes[x].protected && resv0(
                        c.nodes[x].perm) implies pp < x by {
                    assert(mtag(b, pp) && mtag(b, x) && unrel(b, pp, x));
                }
            }
        },
        TPtr::Unknown => {},
    }
}

/// A protector end the tree accepts keeps fact 3.
pub proof fn lemma_fact3_end(a: AbsState, q: nat)
    requires
        ti(a),
        fact3(a),
        tree_end(a, q) is Ok,
    ensures
        fact3(tree_end(a, q)->Ok_0),
{
    if q < a.count {
        if !end_cond(a.nodes[q]) {
            lemma_fact3_unprotect(a, q);
        } else {
            let l = local_set(a, q);
            let f = end_foreign(a, q);
            let k = a.nodes[q].perm == Perm::Active;
            lemma_sep_end(a, q);
            lemma_fact3_apply(a, l, f, k);
            lemma_tapply(a, l, f, k);
            lemma_fact3_unprotect(tapply(a, l, f, k)->Some_0, q);
        }
    }
}

/// An exposure keeps fact 3.
pub proof fn lemma_fact3_expose(a: AbsState, p: TPtr)
    requires
        ti(a),
        fact3(a),
    ensures
        tree_expose(a, p) is Ok,
        fact3(tree_expose(a, p)->Ok_0),
{
    let b = tree_expose(a, p)->Ok_0;
    match p {
        TPtr::Tag(e) => {
            if e < a.count {
                lemma_main_sets(a, e, e);
                assert forall|t: nat| #[trigger] mtag(b, t) == mtag(a, t) by {}
                assert forall|pp: nat, x: nat|
                    #![trigger mtag(b, pp), mtag(b, x)]
                    mtag(b, pp) && mtag(b, x) && unrel(b, pp, x) && b.nodes[pp].protected
                        && b.nodes[pp].initialized && b.nodes[x].protected && resv0(
                        b.nodes[x].perm) implies pp < x by {
                    assert(mtag(a, pp) && mtag(a, x) && unrel(a, pp, x));
                }
            } else {
                assert forall|t: nat| #[trigger] mtag(b, t) == mtag(a, t) by {}
                assert forall|pp: nat, x: nat|
                    #![trigger mtag(b, pp), mtag(b, x)]
                    mtag(b, pp) && mtag(b, x) && unrel(b, pp, x) && b.nodes[pp].protected
                        && b.nodes[pp].initialized && b.nodes[x].protected && resv0(
                        b.nodes[x].perm) implies pp < x by {
                    assert(mtag(a, pp) && mtag(a, x) && unrel(a, pp, x));
                }
            }
        },
        TPtr::Int => {},
        TPtr::Unknown => {
            assert forall|t: nat| #[trigger] mtag(b, t) == mtag(a, t) by {}
            assert forall|pp: nat, x: nat|
                #![trigger mtag(b, pp), mtag(b, x)]
                mtag(b, pp) && mtag(b, x) && unrel(b, pp, x) && b.nodes[pp].protected
                    && b.nodes[pp].initialized && b.nodes[x].protected && resv0(b.nodes[x].perm) implies pp
                < x by {
                assert(mtag(a, pp) && mtag(a, x) && unrel(a, pp, x));
            }
        },
    }
}

pub proof fn lemma_fact3_step(a: AbsState, ev: TEv)
    requires
        ti(a),
        fact3(a),
        tree_step(a, ev) is Ok,
    ensures
        fact3(tree_step(a, ev)->Ok_0),
{
    match ev {
        TEv::Retag(p, g) => lemma_fact3_retag(a, p, g),
        TEv::Access(p, w) => lemma_fact3_access(a, p, w),
        TEv::EndProt(t) => lemma_fact3_end(a, t),
        TEv::Dealloc(p) => lemma_fact3_access(a, p, true),
        TEv::Expose(p) => lemma_fact3_expose(a, p),
    }
}

/// Fact 3 holds on every run the tree accepts.
pub proof fn theorem_fact3(evs: Seq<TEv>)
    requires
        tree_ok(evs),
    ensures
        fact3(tree_run(evs)->Ok_0),
    decreases evs.len(),
{
    if evs.len() == 0 {
        let a = tree_init();
        assert forall|q: nat, x: nat|
            #![trigger mtag(a, q), mtag(a, x)]
            mtag(a, q) && mtag(a, x) && unrel(a, q, x) && a.nodes[q].protected
                && a.nodes[q].initialized && a.nodes[x].protected && resv0(a.nodes[x].perm) implies q
            < x by {}
    } else {
        lemma_tree_prefix(evs);
        theorem_fact3(evs.drop_last());
        lemma_ti_run(evs.drop_last());
        lemma_fact3_step(tree_run(evs.drop_last())->Ok_0, evs.last());
    }
}

// =============================================================================================
// All slots
// =============================================================================================

/// A tag a skipped protector end cannot change by disabling it (theorem 10).
pub open spec fn wsafe(n: WNode) -> bool {
    n.perm == Perm::Disabled || res_im(n.perm) || n.initialized
}

/// No tag of the allocation's tree unrelated to `x` is Active.
pub open spec fn xno_active(a: AbsState, x: nat) -> bool {
    forall|q: nat| #[trigger] mtag(a, q) && unrel(a, q, x) ==> a.nodes[q].perm != Perm::Active
}

/// Slot `j`: its node, and the skipped-end flags (`since_write`, `after_write`). A `Cell` slot
/// sees no access and has no protector: it keeps no flag.
pub open spec fn xperm_j(a: AbsState, d: XDrv, pend: u8, j: int) -> bool {
    let x = kslot(d.s, j);
    let h = d.hold[j];
    if x.chosen && d.s.cell & kbit(j) == 0u8 {
        &&& xsr(x, of_node(a.nodes[h]), x.tree == 0, pend & kbit(j) != 0u8)
        &&& x.tree == 0 && !x.since_write ==> wsafe(of_node(a.nodes[h]))
        &&& x.tree == 0 && !x.after_write ==> wsafe(of_node(a.nodes[h])) || xno_active(a, h)
    } else {
        &&& !x.maybe_disabled
        &&& pend & kbit(j) == 0u8
        &&& x.chosen ==> !x.protected && slot_ok(x)
    }
}

/// Before any write, only the root is Active.
pub open spec fn xw0(a: AbsState, d: XDrv) -> bool {
    !d.s.any_write ==> forall|q: nat| #[trigger] mtag(a, q) && a.nodes[q].perm == Perm::Active ==> q
        == 0
}

/// The permission relation: every slot, pending conflicts `pend`.
#[verifier::opaque]
pub open spec fn xprel(a: AbsState, d: XDrv, pend: u8) -> bool {
    &&& pend < 64
    &&& forall|j: int| 0 <= j < 6 ==> #[trigger] xperm_j(a, d, pend, j)
    &&& xw0(a, d)
}

pub proof fn lemma_xprel_get(a: AbsState, d: XDrv, pend: u8)
    requires
        xprel(a, d, pend),
    ensures
        pend < 64,
        forall|j: int| 0 <= j < 6 ==> #[trigger] xperm_j(a, d, pend, j),
        xw0(a, d),
{
    reveal(xprel);
}

/// `kapply`, `kkeep`, `kwrote` on slot `j`.
pub proof fn lemma_kapply_j(s: KState, lm: u8, fm: u8, wr: bool, j: int)
    requires
        0 <= j < 6,
    ensures
        ({
            let r = kapply(s, lm, fm, wr);
            let ok = r.0 == WATCHED_OK;
            let x = kslot(s, j);
            let nc = s.cell & kbit(j) == 0u8;
            &&& kslot(r.1, j) == step_fn(x, x.chosen && lm & kbit(j) != 0u8 && nc && ok, x.chosen
                && fm & kbit(j) != 0u8 && nc && ok, wr)
            &&& r.0 == check_fn(s.w, s.w.chosen && lm & 1 != 0 && s.cell & 1 == 0, s.w.chosen && fm
                & 1 != 0 && s.cell & 1 == 0, wr)
            &&& r.1.any_write == (s.any_write || (wr && ok))
            &&& r.1.cell == s.cell && r.1.cexposed == s.cexposed
        }),
{
    hide(step_fn);
    hide(check_fn);
    lemma_kapply_shape(s, lm, fm, wr);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
}

/// No access leaves a slot as it is.
pub proof fn lemma_step_none(x: WatchedSlot, wr: bool)
    ensures
        step_fn(x, false, false, wr) == x,
{
}

pub proof fn lemma_kkeep_j(s: KState, keep: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        kslot(kkeep(s, keep), j) == kkeep_slot(kslot(s, j), keep & kbit(j) != 0u8),
        kkeep(s, keep).any_write == s.any_write,
{
    hide(kkeep_slot);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
}

pub proof fn lemma_kwrote_j(s: KState, w: bool, j: int)
    requires
        0 <= j < 6,
    ensures
        kslot(kwrote(s, w), j) == kwrote_slot(kslot(s, j), w),
        kwrote(s, w).any_write == s.any_write,
{
    hide(kwrote_slot);
}

/// The bits of `kkept`.
#[verifier::spinoff_prover]
pub proof fn lemma_kkept_j(s: KState, wr: bool, local0: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        (kkept(s, wr, local0) & kbit(j) != 0u8) == (!wr && kslot(s, j).maybe_disabled && (kslot(s,
            j).active || kslot(s, j).protected) && local0 & kbit(j) != 0u8),
{
    lemma_kmasks_j(s, j);
    let ap = kact_prot(s);
    lemma_m6_kbit(s.w.active || s.w.protected, s.t.active || s.t.protected, s.e1.active
        || s.e1.protected, s.e2.active || s.e2.protected, s.e3.active || s.e3.protected,
        s.e4.active || s.e4.protected, j);
    let b = kbit(j);
    let md = kmaybe_disabled(s);
    assert(((md & ap & local0) & b != 0u8) == (md & b != 0u8 && ap & b != 0u8 && local0 & b != 0u8))
        by (bit_vector)
        requires
            b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
    ;
    lemma_kbit_nonzero(0u8, j);
}

/// An access keeps a safe tag safe.
pub proof fn lemma_wsafe_step(n: WNode, k: K, wr: bool)
    requires
        wn_ok(n),
        kstep(n, k, wr) is Some,
        wsafe(n),
    ensures
        wsafe(kstep(n, k, wr)->Some_0),
{
    lemma_kstep_facts(n, k, wr);
}

/// An access that separates unrelated tags keeps "safe or no unrelated Active tag".
pub proof fn lemma_aw_apply(a: AbsState, l: ISet<nat>, f: ISet<nat>, wr: bool, h: nat)
    requires
        ti(a),
        sep_sets(a, l, f),
        tapply(a, l, f, wr) is Some,
        mtag(a, h),
        wsafe(of_node(a.nodes[h])) || xno_active(a, h),
    ensures
        wsafe(of_node(tapply(a, l, f, wr)->Some_0.nodes[h])) || xno_active(tapply(a, l, f,
            wr)->Some_0, h),
{
    lemma_tapply(a, l, f, wr);
    let b = tapply(a, l, f, wr)->Some_0;
    reveal(ti);
    assert(node_ok(a.nodes[h]));
    assert(apply_step(a, l, f, h, wr) is Some);
    lemma_apply_step(a, l, f, h, wr);
    let kh = kof(l, f, h);
    lemma_kstep_facts(of_node(a.nodes[h]), kh, wr);
    if wsafe(of_node(a.nodes[h])) {
        lemma_wsafe_step(of_node(a.nodes[h]), kh, wr);
    } else if !wsafe(of_node(b.nodes[h])) {
        assert forall|q: nat| #[trigger] mtag(b, q) && unrel(b, q, h) implies b.nodes[q].perm
            != Perm::Active by {
            assert(same_place(b.nodes[q], a.nodes[q]));
            assert(mtag(a, q) && unrel(a, q, h));
            assert(node_ok(a.nodes[q]));
            assert(apply_step(a, l, f, q, wr) is Some);
            lemma_apply_step(a, l, f, q, wr);
            let kq = kof(l, f, q);
            lemma_kstep_facts(of_node(a.nodes[q]), kq, wr);
            if b.nodes[q].perm == Perm::Active {
                assert(a.nodes[q].perm != Perm::Active);
                assert(kq is L && wr);
                assert(kh is F);
            }
        }
    }
}

/// A read makes no tag Active.
pub proof fn lemma_w0_read(a: AbsState, l: ISet<nat>, f: ISet<nat>)
    requires
        ti(a),
        tapply(a, l, f, false) is Some,
        forall|q: nat| #[trigger] mtag(a, q) && a.nodes[q].perm == Perm::Active ==> q == 0,
    ensures
        forall|q: nat| #[trigger] mtag(tapply(a, l, f, false)->Some_0, q) && tapply(a, l, f,
            false)->Some_0.nodes[q].perm == Perm::Active ==> q == 0,
{
    lemma_tapply(a, l, f, false);
    let b = tapply(a, l, f, false)->Some_0;
    assert forall|q: nat| #[trigger] mtag(b, q) && b.nodes[q].perm == Perm::Active implies q == 0 by {
        assert(same_place(b.nodes[q], a.nodes[q]));
        reveal(ti);
        assert(node_ok(a.nodes[q]));
        assert(apply_step(a, l, f, q, false) is Some);
        lemma_apply_step(a, l, f, q, false);
        lemma_kstep_facts(of_node(a.nodes[q]), kof(l, f, q), false);
        assert(mtag(a, q));
    }
}

/// The masks of an access agree with the tree's sets on slot `j` (a `Cell` slot sees no access
/// in the code nor in the tree).
pub open spec fn xmasks_j(a: AbsState, d: XDrv, l: ISet<nat>, f: ISet<nat>, lm: u8, fm: u8,
    local0: u8, j: int) -> bool {
    kslot(d.s, j).chosen && d.s.cell & kbit(j) == 0u8 ==> {
        &&& kind_of(lm & kbit(j) != 0u8, fm & kbit(j) != 0u8) == kof(l, f, d.hold[j])
        &&& !(lm & kbit(j) != 0u8 && fm & kbit(j) != 0u8)
        &&& (local0 & kbit(j) != 0u8) == (kslot(d.s, j).tree != 0 && lm & kbit(j) != 0u8)
    }
}

/// The tree's step of a slot's tag.
pub proof fn lemma_xtree_step(a: AbsState, l: ISet<nat>, f: ISet<nat>, wr: bool, h: nat)
    requires
        tapply(a, l, f, wr) is Some,
        h < a.count,
    ensures
        kstep(of_node(a.nodes[h]), kof(l, f, h), wr) is Some,
        of_node(tapply(a, l, f, wr)->Some_0.nodes[h]) == kstep(of_node(a.nodes[h]), kof(l, f, h),
            wr)->Some_0,
        same_place(tapply(a, l, f, wr)->Some_0.nodes[h], a.nodes[h]),
{
    lemma_tapply(a, l, f, wr);
    assert(apply_step(a, l, f, h, wr) is Some);
    lemma_apply_step(a, l, f, h, wr);
}

/// `W`'s check accepts an access the tree accepts.
pub proof fn lemma_xprel_check(a: AbsState, d: XDrv, pend: u8, l: ISet<nat>, f: ISet<nat>,
    wr: bool, lm: u8, fm: u8, local0: u8)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        tapply(a, l, f, wr) is Some,
        xmasks_j(a, d, l, f, lm, fm, local0, 0),
    ensures
        kapply(d.s, lm, fm, wr).0 == WATCHED_OK,
{
    lemma_kapply_j(d.s, lm, fm, wr, 0);
    lemma_xprel_get(a, d, pend);
    assert(xperm_j(a, d, pend, 0));
    lemma_xstr_get(a, d);
    assert(xslot_ok(a, d, 0));
    assert(kbit(0) == 1u8);
    assert(d.s.cell & 1u8 == 0u8);
    let x = d.s.w;
    if x.chosen {
        let h = d.hold[0];
        lemma_xtree_step(a, l, f, wr, h);
        assert(kbit(0) == 1u8);
        let lw = lm & 1u8 != 0u8;
        let fw = fm & 1u8 != 0u8;
        if pend & kbit(0) != 0u8 {
            lemma_xsr_access_pend(x, of_node(a.nodes[h]), x.tree == 0, lw, fw, wr);
        } else {
            lemma_xsr_access(x, of_node(a.nodes[h]), x.tree == 0, lw, fw, wr, !(x.tree == 0) && lw
                && !wr && x.maybe_disabled && (x.active || x.protected));
        }
    } else {
        lemma_slot_none(x, wr);
    }
}

/// `xsr` does not read `since_write`.
pub proof fn lemma_xsr_wrote(x: WatchedSlot, n: WNode, main: bool, pend: bool, w: bool)
    requires
        xsr(x, n, main, pend),
    ensures
        xsr(kwrote_slot(x, w), n, main, pend),
        slot_node(kwrote_slot(x, w)) == slot_node(x),
{
}

/// A node of the tree satisfies Miri's invariants.
pub proof fn lemma_ti_node(a: AbsState, h: nat)
    requires
        ti(a),
        h < a.count,
    ensures
        node_ok(a.nodes[h]),
        wn_ok(of_node(a.nodes[h])),
{
    reveal(ti);
}

/// The state after an access, slot by slot.
pub open spec fn xacc(d: XDrv, lm: u8, fm: u8, wr: bool, local0: u8, wrote: bool) -> KState {
    kwrote(kkeep(kapply(d.s, lm, fm, wr).1, kkept(d.s, wr, local0)), wrote)
}

#[verifier::spinoff_prover]
pub proof fn lemma_xacc_j(d: XDrv, lm: u8, fm: u8, wr: bool, local0: u8, wrote: bool, j: int)
    requires
        0 <= j < 6,
        kapply(d.s, lm, fm, wr).0 == WATCHED_OK,
    ensures
        ({
            let x = kslot(d.s, j);
            let nc = d.s.cell & kbit(j) == 0u8;
            kslot(xacc(d, lm, fm, wr, local0, wrote), j) == kwrote_slot(kkeep_slot(step_fn(x,
                x.chosen && lm & kbit(j) != 0u8 && nc, x.chosen && fm & kbit(j) != 0u8 && nc, wr),
                !wr && x.maybe_disabled && (x.active || x.protected) && local0 & kbit(j) != 0u8),
                wrote)
        }),
        xacc(d, lm, fm, wr, local0, wrote).any_write == (d.s.any_write || wr),
        xacc(d, lm, fm, wr, local0, wrote).cell == d.s.cell,
        xacc(d, lm, fm, wr, local0, wrote).cexposed == d.s.cexposed,
{
    hide(kapply);
    hide(kkeep);
    hide(kwrote);
    hide(kkept);
    hide(step_fn);
    hide(kkeep_slot);
    hide(kwrote_slot);
    let r = kapply(d.s, lm, fm, wr);
    let keep = kkept(d.s, wr, local0);
    lemma_kapply_j(d.s, lm, fm, wr, j);
    lemma_kkeep_j(r.1, keep, j);
    lemma_kwrote_j(kkeep(r.1, keep), wrote, j);
    lemma_kkept_j(d.s, wr, local0, j);
    assert(kkeep(r.1, keep).cell == r.1.cell && kkeep(r.1, keep).cexposed == r.1.cexposed) by {
        reveal(kkeep);
    }
    assert(kwrote(kkeep(r.1, keep), wrote).cell == r.1.cell && kwrote(kkeep(r.1, keep),
        wrote).cexposed == r.1.cexposed) by {
        reveal(kwrote);
        reveal(kkeep);
    }
}

/// A filled slot's node after an access the tree and the code accept.
#[verifier::spinoff_prover]
pub proof fn lemma_xperm_access_sr(a: AbsState, d: XDrv, pend: u8, l: ISet<nat>, f: ISet<nat>,
    wr: bool, lm: u8, fm: u8, local0: u8, wrote: bool, j: int)
    requires
        xrel(a, d),
        xperm_j(a, d, pend, j),
        0 <= j < 6,
        kslot(d.s, j).chosen,
        d.s.cell & kbit(j) == 0u8,
        tapply(a, l, f, wr) is Some,
        xmasks_j(a, d, l, f, lm, fm, local0, j),
        kapply(d.s, lm, fm, wr).0 == WATCHED_OK,
    ensures
        xsr(kslot(xacc(d, lm, fm, wr, local0, wrote), j), of_node(tapply(a, l, f,
            wr)->Some_0.nodes[d.hold[j]]), kslot(d.s, j).tree == 0, (pend & !fm) & kbit(j) != 0u8),
        kslot(xacc(d, lm, fm, wr, local0, wrote), j).tree == kslot(d.s, j).tree,
        kslot(xacc(d, lm, fm, wr, local0, wrote), j).chosen,
        kslot(xacc(d, lm, fm, wr, local0, wrote), j).since_write == (kslot(d.s, j).since_write
            && !wrote),
        kslot(xacc(d, lm, fm, wr, local0, wrote), j).after_write == kslot(d.s, j).after_write,
{
    hide(kapply);
    hide(kkeep);
    hide(kwrote);
    hide(kkept);
    hide(step_fn);
    let x = kslot(d.s, j);
    lemma_xacc_j(d, lm, fm, wr, local0, wrote, j);
    lemma_andnot_bits6(pend, fm, j);
    lemma_xstr_get(a, d);
    assert(xslot_ok(a, d, j));
    let h = d.hold[j];
    let n = of_node(a.nodes[h]);
    lemma_xtree_step(a, l, f, wr, h);
    let b = tapply(a, l, f, wr)->Some_0;
    let n2 = of_node(b.nodes[h]);
    let lj = lm & kbit(j) != 0u8;
    let fj = fm & kbit(j) != 0u8;
    let main = x.tree == 0;
    let kj = !wr && x.maybe_disabled && (x.active || x.protected) && local0 & kbit(j) != 0u8;
    lemma_slot_keep(x, lj, fj, wr);
    if pend & kbit(j) != 0u8 {
        lemma_xsr_access_pend(x, n, main, lj, fj, wr);
        assert(!kj);
        assert(kkeep_slot(step_fn(x, lj, fj, wr), false) == step_fn(x, lj, fj, wr));
        lemma_xsr_wrote(step_fn(x, lj, fj, wr), n2, main, !fj && !(lj && wr), wrote);
        if lj && wr {
            assert(!fj);
        }
    } else {
        lemma_xsr_access(x, n, main, lj, fj, wr, kj);
        lemma_xsr_wrote(kkeep_slot(step_fn(x, lj, fj, wr), kj), n2, main, false, wrote);
    }
}

/// One slot after an access the tree and the code accept.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xprel_apply_j(a: AbsState, d: XDrv, pend: u8, l: ISet<nat>, f: ISet<nat>,
    wr: bool, lm: u8, fm: u8, local0: u8, wrote: bool, j: int)
    requires
        xrel(a, d),
        xperm_j(a, d, pend, j),
        0 <= j < 6,
        sep_sets(a, l, f),
        tapply(a, l, f, wr) is Some,
        xmasks_j(a, d, l, f, lm, fm, local0, j),
        wrote ==> wr && (kslot(d.s, j).chosen && d.s.cell & kbit(j) == 0u8 ==> !(kof(l, f,
            d.hold[j]) is N)),
        kapply(d.s, lm, fm, wr).0 == WATCHED_OK,
    ensures
        xperm_j(tapply(a, l, f, wr)->Some_0, XDrv { s: xacc(d, lm, fm, wr, local0, wrote), ..d },
            pend & !fm, j),
{
    hide(xsr);
    hide(xacc);
    let b = tapply(a, l, f, wr)->Some_0;
    let s2 = xacc(d, lm, fm, wr, local0, wrote);
    let d2 = XDrv { s: s2, ..d };
    let x = kslot(d.s, j);
    lemma_andnot_bits6(pend, fm, j);
    lemma_xacc_j(d, lm, fm, wr, local0, wrote, j);
    if x.chosen && d.s.cell & kbit(j) != 0u8 {
        // A `Cell` slot: no access, no flag.
        lemma_step_none(x, wr);
        reveal(xacc);
        lemma_kbit_nonzero(0u8, j);
    } else if x.chosen {
        lemma_xperm_access_sr(a, d, pend, l, f, wr, lm, fm, local0, wrote, j);
        lemma_xstr_get(a, d);
        assert(xslot_ok(a, d, j));
        let h = d.hold[j];
        let n = of_node(a.nodes[h]);
        lemma_xtree_step(a, l, f, wr, h);
        lemma_ti_node(a, h);
        let y = kslot(s2, j);
        lemma_kstep_facts(n, kof(l, f, h), wr);
        if x.tree == 0 && !y.since_write {
            if wrote {
                assert(!(kof(l, f, h) is N));
            } else {
                assert(!x.since_write);
                lemma_wsafe_step(n, kof(l, f, h), wr);
            }
        }
        if x.tree == 0 && !y.after_write {
            assert(!x.after_write);
            assert(mtag(a, h));
            lemma_aw_apply(a, l, f, wr, h);
        }
    } else {
        reveal(xacc);
        lemma_xacc_j(d, lm, fm, wr, local0, wrote, j);
        lemma_slot_none(x, wr);
        lemma_kbit_nonzero(0u8, j);
    }
}

/// An access the tree accepts, with the masks of its sets: the code accepts it, and the
/// relation holds after it (a foreign access ends a pending conflict).
pub proof fn lemma_xprel_apply(a: AbsState, d: XDrv, pend: u8, l: ISet<nat>, f: ISet<nat>,
    wr: bool, lm: u8, fm: u8, local0: u8, wrote: bool)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        sep_sets(a, l, f),
        tapply(a, l, f, wr) is Some,
        forall|j: int| 0 <= j < 6 ==> #[trigger] xmasks_j(a, d, l, f, lm, fm, local0, j),
        wrote ==> wr && forall|j: int|
            0 <= j < 6 && #[trigger] kslot(d.s, j).chosen && d.s.cell & kbit(j) == 0u8 ==> !(kof(
                l, f, d.hold[j]) is N),
    ensures
        kapply(d.s, lm, fm, wr).0 == WATCHED_OK,
        xprel(tapply(a, l, f, wr)->Some_0, XDrv { s: xacc(d, lm, fm, wr, local0, wrote), ..d },
            pend & !fm),
{
    hide(kapply);
    hide(kkeep);
    hide(kwrote);
    hide(kkept);
    hide(xperm_j);
    hide(xmasks_j);
    hide(xacc);
    let b = tapply(a, l, f, wr)->Some_0;
    let r = kapply(d.s, lm, fm, wr);
    let s2 = xacc(d, lm, fm, wr, local0, wrote);
    let d2 = XDrv { s: s2, ..d };
    assert(xmasks_j(a, d, l, f, lm, fm, local0, 0));
    lemma_xprel_check(a, d, pend, l, f, wr, lm, fm, local0);
    lemma_xprel_get(a, d, pend);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xperm_j(b, d2, pend & !fm, j) by {
        assert(xperm_j(a, d, pend, j));
        assert(xmasks_j(a, d, l, f, lm, fm, local0, j));
        lemma_xprel_apply_j(a, d, pend, l, f, wr, lm, fm, local0, wrote, j);
    }
    lemma_xacc_j(d, lm, fm, wr, local0, wrote, 0);
    lemma_xstr_get(a, d);
    if !s2.any_write {
        assert(!wr);
        lemma_w0_read(a, l, f);
    }
    assert(pend & !fm < 64) by {
        assert(pend & !fm <= pend) by (bit_vector);
    }
    reveal(xprel);
}

// =============================================================================================
// Events
// =============================================================================================

pub proof fn lemma_kkeep_slot_false(x: WatchedSlot)
    ensures
        kkeep_slot(x, false) == x,
        kwrote_slot(x, false) == x,
{
}

pub proof fn lemma_kkeep_zero(s: KState)
    ensures
        kkeep(s, 0u8) == s,
{
    hide(kkeep_slot);
    assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8 && 0u8 & 4u8 == 0u8 && 0u8 & 8u8 == 0u8 && 0u8
        & 16u8 == 0u8 && 0u8 & 32u8 == 0u8) by (bit_vector);
    lemma_kkeep_slot_false(s.w);
    lemma_kkeep_slot_false(s.t);
    lemma_kkeep_slot_false(s.e1);
    lemma_kkeep_slot_false(s.e2);
    lemma_kkeep_slot_false(s.e3);
    lemma_kkeep_slot_false(s.e4);
}

pub proof fn lemma_kkept_zero(s: KState, wr: bool)
    ensures
        kkept(s, wr, 0u8) == 0u8,
{
    let x = kmaybe_disabled(s) & kact_prot(s);
    assert(x & 0u8 == 0u8) by (bit_vector);
}

pub proof fn lemma_kwrote_false(s: KState)
    ensures
        kwrote(s, false) == s,
{
    hide(kwrote_slot);
    lemma_kkeep_slot_false(s.w);
    lemma_kkeep_slot_false(s.t);
    lemma_kkeep_slot_false(s.e1);
    lemma_kkeep_slot_false(s.e2);
    lemma_kkeep_slot_false(s.e3);
    lemma_kkeep_slot_false(s.e4);
}

/// A known tag of the allocation's tree: `kaccess` is the main access.
pub proof fn lemma_kaccess_main_branch(s: KState, c: u8, wr: bool)
    requires
        !s.lost,
        c <= 0xCDu8,
        s.tree_count == 0 || ktree_of(s, c) == 0,
        c != WATCHED_EXPOSED_TAG,
    ensures
        ({
            let r = kapply(s, kbelow(c), !kbelow(c) & 63u8, wr);
            kaccess(s, c, wr, true) == (r.0, kwrote(r.1, r.0 == WATCHED_OK && wr))
        }),
{
    hide(kapply);
    hide(kwrote);
    hide(kwild);
}

/// The main access's masks agree with the tree's sets.
pub proof fn lemma_xmasks_main(a: AbsState, d: XDrv, e: nat, j: int)
    requires
        xrel(a, d),
        e < a.count,
        d.tags[e as int] <= 0xCDu8,
        a.nodes[eff(a, e)].main,
        0 <= j < 6,
    ensures
        ({
            let x = eff(a, e);
            let b = kbelow(d.tags[e as int]);
            &&& xmasks_j(a, d, local_set(a, x), foreign_set(a, x), b, !b & 63u8, 0u8, j)
            &&& kslot(d.s, j).chosen && d.s.cell & kbit(j) == 0u8 ==> !(kof(local_set(a, x),
                foreign_set(a, x), d.hold[j]) is N)
        }),
{
    lemma_xstr_get(a, d);
    let c = d.tags[e as int];
    let x = eff(a, e);
    let b = kbelow(c);
    assert(xtag_ok(a, d, e));
    lemma_kbelow_lt(c);
    lemma_andnot_bits6(63u8, b, j);
    assert((!b & 63u8) == (63u8 & !b)) by (bit_vector);
    lemma_and6_bit(63u8, 63u8, 63u8, 63u8, 63u8, 63u8, kbit(j));
    lemma_kbit_nonzero(0u8, j);
    if kslot(d.s, j).chosen && d.s.cell & kbit(j) == 0u8 {
        assert(xslot_ok(a, d, j));
        let h = d.hold[j];
        lemma_main_sets(a, e, h);
        if b & kbit(j) != 0u8 {
            lemma_ti_pair(a, e, h);
        }
    }
}

/// An access through a known tag of the allocation's tree, at an event that is not a protector
/// end (no conflict pending).
pub proof fn lemma_xprel_access_main(a: AbsState, d: XDrv, e: nat, wr: bool)
    requires
        !d.s.lost,
        xrel(a, d),
        xprel(a, d, 0u8),
        e < a.count,
        d.tags[e as int] <= 0xCDu8,
        d.s.tree_count == 0 || ktree_of(d.s, d.tags[e as int]) == 0,
        tree_access(a, TPtr::Tag(e), wr) is Ok,
    ensures
        kaccess(d.s, d.tags[e as int], wr, true).0 == WATCHED_OK,
        xprel(tree_access(a, TPtr::Tag(e), wr)->Ok_0, XDrv {
            s: kaccess(d.s, d.tags[e as int], wr, true).1,
            ..d
        }, 0u8),
        forall|j: int|
            0 <= j < 6 && #[trigger] xexact(a, d, j) ==> xexact(tree_access(a, TPtr::Tag(e),
                wr)->Ok_0, XDrv { s: kaccess(d.s, d.tags[e as int], wr, true).1, ..d }, j),
{
    hide(kaccess);
    hide(kapply);
    hide(kwrote);
    lemma_xstr_get(a, d);
    let c = d.tags[e as int];
    let x = eff(a, e);
    let b = kbelow(c);
    assert(xtag_ok(a, d, e));
    assert(a.nodes[x].main) by {
        if d.s.tree_count == 0 {
            if ktree_of(d.s, c) != 0 {
                assert(false);
            }
        }
    }
    lemma_main_sets(a, e, e);
    let l = local_set(a, x);
    let f = foreign_set(a, x);
    assert(tree_access(a, TPtr::Tag(e), wr) == opt_out(tapply(a, l, f, wr)));
    lemma_sep_main(a, e);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xmasks_j(a, d, l, f, b, !b & 63u8, 0u8, j)
        by {
        lemma_xmasks_main(a, d, e, j);
    }
    assert(wr ==> forall|j: int|
        0 <= j < 6 && #[trigger] kslot(d.s, j).chosen && d.s.cell & kbit(j) == 0u8 ==> !(kof(l,
            f, d.hold[j]) is N)) by {
        assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(d.s, j).chosen && d.s.cell & kbit(j)
            == 0u8 implies !(kof(l, f, d.hold[j]) is N) by {
            lemma_xmasks_main(a, d, e, j);
        }
    }
    lemma_xprel_apply(a, d, 0u8, l, f, wr, b, !b & 63u8, 0u8, wr);
    lemma_xexact_apply(a, d, 0u8, l, f, wr, b, !b & 63u8, 0u8, wr);
    lemma_kaccess_main_branch(d.s, c, wr);
    let r = kapply(d.s, b, !b & 63u8, wr);
    lemma_kkept_zero(d.s, wr);
    lemma_kkeep_zero(r.1);
    assert(xacc(d, b, !b & 63u8, wr, 0u8, wr) == kwrote(r.1, wr));
    assert(0u8 & !(!b & 63u8) == 0u8) by (bit_vector);
}

/// With no conflict pending, an exposed slot that is not flagged has its tag's candidacy.
pub proof fn lemma_xcand_from_prel(a: AbsState, d: XDrv, own: u8, wr: bool)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        kmaybe_disabled(d.s) & kexposed(d.s) & !own == 0u8,
    ensures
        xcand_ok(a, d, own, wr),
{
    lemma_xprel_get(a, d, 0u8);
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    assert forall|j: int|
        0 <= j < 6 && #[trigger] kslot(d.s, j).chosen && kslot(d.s, j).exposed && own & kbit(j)
            == 0u8 && d.s.cell & kbit(j) == 0u8 implies cand_fn(kslot(d.s, j), wr) == is_cand(a,
            d.hold[j], wr) by {
        let x = kslot(d.s, j);
        assert(xperm_j(a, d, 0u8, j));
        assert(xslot_ok(a, d, j));
        assert(xslot_exp(a, d, j));
        lemma_kmasks_j(d.s, j);
        let md = kmaybe_disabled(d.s);
        let ex = kexposed(d.s);
        let b = kbit(j);
        assert(((md & ex & !own) & b != 0u8) == (md & b != 0u8 && ex & b != 0u8 && own & b == 0u8))
            by (bit_vector)
            requires
                b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
        ;
        lemma_kbit_nonzero(md & ex & !own, j);
        lemma_kbit_nonzero(0u8, j);
        assert(!x.maybe_disabled);
        assert(slot_node(x) == of_node(a.nodes[d.hold[j]]));
    }
}

/// The root of a wildcard tree is the lowest ancestor of its tags.
pub proof fn lemma_lowest_root(a: AbsState, d: XDrv, x: nat, t: u8)
    requires
        xrel(a, d),
        1 <= t <= d.s.tree_count,
        x < a.count,
        a.nodes[x].ancestors.contains(d.roots[t as int]),
    ensures
        lowest(a, x) == d.roots[t as int],
{
    lemma_xstr_get(a, d);
    assert(xroot_ok(a, d, t as int));
    lemma_lowest(a, x);
    let r = d.roots[t as int];
    let lo = lowest(a, x);
    assert(lo <= r);
    reveal(ti);
    assert(a.nodes[r].ancestors.contains(lo));
}

/// `watched_wildcard` when it proceeds.
pub proof fn lemma_kwild_ok(s: KState, wr: bool, own: u8, older: u8, has_older: bool, local0: u8,
    foreign0: u8)
    requires
        kwild(s, wr, own, older, has_older, local0, foreign0).0 == WATCHED_OK,
    ensures
        kwild_pre(s, wr, own, older, has_older) == WATCHED_OK,
        ({
            let lm = local0 | kwild_local(s, wr, own);
            let fm = foreign0 | kwild_foreign(s, wr, own, older, has_older);
            &&& kapply(s, lm, fm, wr).0 == WATCHED_OK
            &&& kwild(s, wr, own, older, has_older, local0, foreign0).1 == kkeep(kapply(s, lm, fm,
                wr).1, kkept(s, wr, local0))
        }),
{
    hide(kapply);
    hide(kwild_pre);
    hide(kwild_local);
    hide(kwild_foreign);
    hide(kkeep);
    hide(kkept);
    hide(kcands);
    let lm = local0 | kwild_local(s, wr, own);
    let fm = foreign0 | kwild_foreign(s, wr, own, older, has_older);
    assert(lm & 0xFFu8 == lm && fm & 0xFFu8 == fm) by (bit_vector);
}

/// A bit of `kwild_local` is a slot of the allocation's tree.
pub proof fn lemma_kwild_local_main(a: AbsState, d: XDrv, wr: bool, own: u8, j: int)
    requires
        xrel(a, d),
        0 <= j < 6,
        kwild_local(d.s, wr, own) & kbit(j) != 0u8,
    ensures
        kslot(d.s, j).chosen,
        kslot(d.s, j).tree == 0,
{
    lemma_xstr_get(a, d);
    let m = (kcands(d.s, wr) & !own) & xmain(d.s);
    let all = kpaths_all(d.s, m);
    lemma_andnot_bits6(all & xmain(d.s), own, j);
    lemma_andnot_bits6(all, xmain(d.s), j);
    lemma_kmasks_j(d.s, j);
    lemma_ktree_slots_j(d.s, 0, j);
    lemma_kbit_nonzero(0u8, j);
    assert(xslot_ok(a, d, j));
}

/// A bit of `kwild_foreign` is a filled slot outside the source tree.
pub proof fn lemma_kwild_foreign_bits(s: KState, wr: bool, own: u8, older: u8, has_older: bool,
    j: int)
    requires
        0 <= j < 6,
        kwild_foreign(s, wr, own, older, has_older) & kbit(j) != 0u8,
    ensures
        own & kbit(j) == 0u8,
        kwild_local(s, wr, own) & kbit(j) == 0u8,
{
    let y = kpaths_any(s, kcands(s, wr) & !own);
    let z = if has_older { !older & 63u8 } else { 0u8 };
    lemma_foreign_bit(kchosen(s), own, kwild_local(s, wr, own), y, z, j);
}

/// The masks of a wildcard access from wildcard tree `t` (source tag `e`), slot by slot.
#[verifier::spinoff_prover]
pub proof fn lemma_xmasks_wild_tag(a: AbsState, d: XDrv, e: nat, t: u8, wr: bool, j: int)
    requires
        xdec_pre(a, d, t, wr),
        1 <= t,
        e < a.count,
        d.tags[e as int] <= 0xCDu8,
        ktree_of(d.s, d.tags[e as int]) == t,
        !wild_ub(a, xown_set(a, d, t), xroot(d, t), wr),
        kwild_pre(d.s, wr, xown(d, t), xolder(d, t), true) == WATCHED_OK,
        0 <= j < 6,
    ensures
        ({
            let x = eff(a, e);
            let w = wild_access(a, xown_set(a, d, t), xroot(d, t), wr);
            let ls = wild_src_sets(a, x, w.1, w.2);
            let bl = kbelow(d.tags[e as int]);
            let own = xown(d, t);
            let lm = bl | kwild_local(d.s, wr, own);
            let fm = (own & !bl) | kwild_foreign(d.s, wr, own, xolder(d, t), true);
            xmasks_j(a, d, ls.0, ls.1, lm, fm, bl, j)
        }),
{
    let x = eff(a, e);
    let own = xown(d, t);
    let w = wild_access(a, xown_set(a, d, t), xroot(d, t), wr);
    let ls = wild_src_sets(a, x, w.1, w.2);
    let bl = kbelow(d.tags[e as int]);
    let kl = kwild_local(d.s, wr, own);
    let kf = kwild_foreign(d.s, wr, own, xolder(d, t), true);
    let lm = bl | kl;
    let fm = (own & !bl) | kf;
    lemma_xstr_get(a, d);
    assert(xtag_ok(a, d, e));
    lemma_main_sets(a, e, e);
    assert(lowest(a, x) == d.roots[t as int]) by {
        lemma_lowest_root(a, d, x, t);
    }
    if kslot(d.s, j).chosen && d.s.cell & kbit(j) == 0u8 {
        let h = d.hold[j];
        assert(xslot_ok(a, d, j));
        theorem_kwild(a, d, t, wr);
        assert(kslot(d.s, j).chosen);
        lemma_xdec_own(a, d, t, j);
        lemma_main_sets(a, e, h);
        lemma_or_bits(bl, kl, j);
        lemma_or_bits(own & !bl, kf, j);
        lemma_andnot_bits6(own, bl, j);
        if kl & kbit(j) != 0u8 {
            lemma_kwild_local_main(a, d, wr, own, j);
        }
        if kf & kbit(j) != 0u8 {
            lemma_kwild_foreign_bits(d.s, wr, own, xolder(d, t), true, j);
        }
        if bl & kbit(j) != 0u8 {
            // An ancestor of the source is in its tree.
            assert(a.nodes[e].ancestors.contains(h));
            assert(!a.nodes[h].cell);
            assert(local_set(a, x).contains(h));
            assert(a.nodes[x].ancestors.contains(h));
            lemma_ti_pair(a, x, h);
            assert(a.nodes[x].ancestors.contains(d.roots[t as int]));
            assert(!a.nodes[x].main);
            assert(!a.nodes[h].main);
            assert(kslot(d.s, j).tree != 0);
            // `h` is in the source tree: its root is an ancestor of `h`.
            reveal(ti);
            if d.roots[t as int] <= h {
                assert(a.nodes[h].ancestors.contains(d.roots[t as int]));
            } else {
                assert(a.nodes[d.roots[t as int]].ancestors.contains(h));
                assert(xroot_ok(a, d, t as int));
            }
            assert(xown_set(a, d, t).contains(h));
        }
    }
}

/// The masks of a wildcard access through a pointer created from an integer, slot by slot.
pub proof fn lemma_xmasks_wild_int(a: AbsState, d: XDrv, wr: bool, j: int)
    requires
        xdec_pre(a, d, 0u8, wr),
        !wild_ub(a, ISet::empty(), None, wr),
        kwild_pre(d.s, wr, 0u8, 0u8, false) == WATCHED_OK,
        0 <= j < 6,
    ensures
        ({
            let w = wild_access(a, ISet::empty(), None, wr);
            let lm = 0u8 | kwild_local(d.s, wr, 0u8);
            let fm = 0u8 | kwild_foreign(d.s, wr, 0u8, 0u8, false);
            xmasks_j(a, d, w.1, w.2, lm, fm, 0u8, j)
        }),
{
    let kl = kwild_local(d.s, wr, 0u8);
    let kf = kwild_foreign(d.s, wr, 0u8, 0u8, false);
    assert((0u8 | kl) == kl && (0u8 | kf) == kf) by (bit_vector);
    lemma_kbit_nonzero(0u8, j);
    assert(xown(d, 0u8) == 0u8 && xolder(d, 0u8) == 0u8);
    assert(xown_set(a, d, 0u8) == ISet::<nat>::empty() && xroot(d, 0u8) == None::<nat>);
    if kslot(d.s, j).chosen && d.s.cell & kbit(j) == 0u8 {
        theorem_kwild(a, d, 0u8, wr);
        if kl & kbit(j) != 0u8 {
            lemma_kwild_local_main(a, d, wr, 0u8, j);
        }
        if kf & kbit(j) != 0u8 {
            lemma_kwild_foreign_bits(d.s, wr, 0u8, 0u8, false, j);
        }
    }
}

/// `kaccess` of a wildcard access.
pub proof fn lemma_kaccess_wild_branch(s: KState, c: u8, wr: bool)
    ensures
        !s.lost && c == WATCHED_EXPOSED_TAG && s.exposed_values && !s.unknown_exposed ==> kaccess(s, c, wr,
            true) == kwild(s, wr, 0, 0, false, 0, 0),
        !s.lost && c <= 0xCDu8 && s.tree_count != 0 && ktree_of(s, c) != 0 && !s.unknown_exposed ==> ({
            let t = ktree_of(s, c);
            let own = ktree_slots(s, t);
            let older = if t < 14 { s.tree_older[t as int] } else { 0u8 };
            kaccess(s, c, wr, true) == kwild(s, wr, own, older, true, kbelow(c), own & !kbelow(c))
        }),
        c <= 0xCDu8 && s.tree_count != 0 && ktree_of(s, c) != 0 && s.unknown_exposed ==> kaccess(
            s, c, wr, true).0 != WATCHED_OK,
        c == WATCHED_EXPOSED_TAG && !(s.exposed_values && !s.unknown_exposed) ==> kaccess(s, c, wr,
            true).0 != WATCHED_OK,
{
    hide(kapply);
    hide(kwrote);
    hide(kwild);
}

/// A wildcard access through a pointer created from an integer, accepted by the tree and the
/// code, keeps the relation.
pub proof fn lemma_xprel_access_int(a: AbsState, d: XDrv, wr: bool)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        tree_access(a, TPtr::Int, wr) is Ok,
        kaccess(d.s, WATCHED_EXPOSED_TAG, wr, true).0 == WATCHED_OK,
    ensures
        xprel(tree_access(a, TPtr::Int, wr)->Ok_0, XDrv {
            s: kaccess(d.s, WATCHED_EXPOSED_TAG, wr, true).1,
            ..d
        }, 0u8),
        forall|j: int|
            0 <= j < 6 && #[trigger] xexact(a, d, j) ==> xexact(tree_access(a, TPtr::Int,
                wr)->Ok_0, XDrv { s: kaccess(d.s, WATCHED_EXPOSED_TAG, wr, true).1, ..d }, j),
{
    hide(kaccess);
    hide(kwild);
    hide(kapply);
    hide(kwild_local);
    hide(kwild_foreign);
    hide(kwild_pre);
    lemma_klost(d.s);
    lemma_kaccess_wild_branch(d.s, WATCHED_EXPOSED_TAG, wr);
    let s = d.s;
    assert(s.exposed_values && !s.unknown_exposed);
    lemma_kwild_ok(s, wr, 0u8, 0u8, false, 0u8, 0u8);
    let pre = kwild_pre(s, wr, 0u8, 0u8, false);
    assert(pre == WATCHED_OK);
    reveal(kwild_pre);
    assert(!s.many_exposed);
    assert(kmaybe_disabled(s) & kexposed(s) & !0u8 == 0u8);
    lemma_xcand_from_prel(a, d, 0u8, wr);
    assert(xdec_pre(a, d, 0u8, wr));
    lemma_tree_wild_ok(a, None, wr);
    let w = wild_access(a, ISet::empty(), None, wr);
    lemma_xstr_get(a, d);
    lemma_sep_wild(a, ISet::empty(), None, wr, w.1, w.2);
    let lm = 0u8 | kwild_local(s, wr, 0u8);
    let fm = 0u8 | kwild_foreign(s, wr, 0u8, 0u8, false);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xmasks_j(a, d, w.1, w.2, lm, fm, 0u8, j) by {
        lemma_xmasks_wild_int(a, d, wr, j);
    }
    lemma_xprel_apply(a, d, 0u8, w.1, w.2, wr, lm, fm, 0u8, false);
    lemma_xexact_apply(a, d, 0u8, w.1, w.2, wr, lm, fm, 0u8, false);
    lemma_kwrote_false(kkeep(kapply(s, lm, fm, wr).1, kkept(s, wr, 0u8)));
    assert(0u8 & !fm == 0u8) by (bit_vector);
}

/// A wildcard access through a tag of a wildcard tree, accepted by the tree and the code, keeps
/// the relation.
pub proof fn lemma_xprel_access_wtag(a: AbsState, d: XDrv, e: nat, wr: bool)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        e < a.count,
        d.tags[e as int] <= 0xCDu8,
        d.s.tree_count != 0,
        ktree_of(d.s, d.tags[e as int]) != 0,
        tree_access(a, TPtr::Tag(e), wr) is Ok,
        kaccess(d.s, d.tags[e as int], wr, true).0 == WATCHED_OK,
    ensures
        xprel(tree_access(a, TPtr::Tag(e), wr)->Ok_0, XDrv {
            s: kaccess(d.s, d.tags[e as int], wr, true).1,
            ..d
        }, 0u8),
        forall|j: int|
            0 <= j < 6 && #[trigger] xexact(a, d, j) ==> xexact(tree_access(a, TPtr::Tag(e),
                wr)->Ok_0, XDrv { s: kaccess(d.s, d.tags[e as int], wr, true).1, ..d }, j),
{
    hide(kaccess);
    hide(kwild);
    hide(kapply);
    hide(kwild_local);
    hide(kwild_foreign);
    hide(kwild_pre);
    let s = d.s;
    let c = d.tags[e as int];
    lemma_klost(s);
    lemma_kaccess_wild_branch(s, c, wr);
    assert(!s.unknown_exposed);
    lemma_xstr_get(a, d);
    assert(xtag_ok(a, d, e));
    let t = ktree_of(s, c);
    assert(1 <= t <= s.tree_count);
    let own = ktree_slots(s, t);
    let older = s.tree_older[t as int];
    assert(own == xown(d, t) && older == xolder(d, t));
    let bl = kbelow(c);
    lemma_kwild_ok(s, wr, own, older, true, bl, own & !bl);
    reveal(kwild_pre);
    assert(!s.many_exposed);
    lemma_xcand_from_prel(a, d, own, wr);
    assert(xdec_pre(a, d, t, wr));
    let x = eff(a, e);
    lemma_main_sets(a, e, e);
    assert(!a.nodes[x].main);
    assert(tree_access(a, TPtr::Tag(e), wr) == tree_wild(a, Some(x), wr));
    lemma_tree_wild_ok(a, Some(x), wr);
    lemma_lowest_root(a, d, x, t);
    let r = d.roots[t as int];
    let ownset = tree_set(a, r);
    assert(ownset == xown_set(a, d, t) && Some(r) == xroot(d, t));
    let w = wild_access(a, ownset, Some(r), wr);
    let ls = wild_src_sets(a, x, w.1, w.2);
    // The tree's sets separate unrelated tags (as for fact 3).
    lemma_lowest(a, x);
    assert forall|tt: nat| #[trigger] ownset.contains(tt) implies tt < a.count
        && !a.nodes[tt].main by {
        lemma_ti_pair(a, tt, r);
        lemma_ti_pair(a, x, r);
    }
    assert forall|tt: nat| mtag(a, tt) implies (#[trigger] ls.0.contains(tt)) == w.1.contains(tt) by {
        if local_set(a, x).contains(tt) {
            lemma_ti_pair(a, x, tt);
        }
    }
    assert forall|tt: nat| mtag(a, tt) implies (#[trigger] ls.1.contains(tt)) == w.2.contains(tt) by {
        if ownset.contains(tt) {
            lemma_ti_pair(a, tt, r);
            lemma_ti_pair(a, x, r);
        }
    }
    lemma_sep_wild(a, ownset, Some(r), wr, ls.0, ls.1);
    let lm = bl | kwild_local(s, wr, own);
    let fm = (own & !bl) | kwild_foreign(s, wr, own, older, true);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xmasks_j(a, d, ls.0, ls.1, lm, fm, bl, j) by {
        lemma_xmasks_wild_tag(a, d, e, t, wr, j);
    }
    lemma_xprel_apply(a, d, 0u8, ls.0, ls.1, wr, lm, fm, bl, false);
    lemma_xexact_apply(a, d, 0u8, ls.0, ls.1, wr, lm, fm, bl, false);
    lemma_kwrote_false(kkeep(kapply(s, lm, fm, wr).1, kkept(s, wr, bl)));
    assert(0u8 & !fm == 0u8) by (bit_vector);
}

/// Any access the tree and the code accept keeps the relation (no conflict pending).
pub proof fn lemma_xprel_access(a: AbsState, d: XDrv, p: TPtr, wr: bool)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        tree_access(a, p, wr) is Ok,
        kaccess(d.s, xtag(d, p), wr, true).0 == WATCHED_OK,
    ensures
        xprel(tree_access(a, p, wr)->Ok_0, XDrv { s: kaccess(d.s, xtag(d, p), wr, true).1, ..d },
            0u8),
        forall|j: int|
            0 <= j < 6 && #[trigger] xexact(a, d, j) ==> xexact(tree_access(a, p, wr)->Ok_0,
                XDrv { s: kaccess(d.s, xtag(d, p), wr, true).1, ..d }, j),
{
    hide(kaccess);
    hide(tree_access);
    lemma_klost(d.s);
    lemma_xstr_get(a, d);
    match p {
        TPtr::Int => {
            lemma_kaccess_wild_branch(d.s, WATCHED_EXPOSED_TAG, wr);
            lemma_xprel_access_int(a, d, wr);
        },
        TPtr::Tag(e) => {
            reveal(tree_access);
            assert(e < a.count);
            assert(xtag_ok(a, d, e));
            let c = d.tags[e as int];
            if c == WATCHED_UNKNOWN_TAG {
                reveal(kaccess);
                assert(false);
            } else if d.s.tree_count == 0 || ktree_of(d.s, c) == 0 {
                lemma_xprel_access_main(a, d, e, wr);
            } else {
                lemma_xprel_access_wtag(a, d, e, wr);
            }
        },
        TPtr::Unknown => {
            reveal(tree_access);
        },
    }
}

/// A deallocation the tree and the code accept keeps the relation.
pub proof fn lemma_xprel_dealloc(a: AbsState, d: XDrv, p: TPtr)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        tree_dealloc(a, p) is Ok,
        kdealloc(d.s, xtag(d, p), true).0 == WATCHED_OK,
    ensures
        xprel(tree_dealloc(a, p)->Ok_0, XDrv { s: kdealloc(d.s, xtag(d, p), true).1, ..d }, 0u8),
        forall|j: int|
            0 <= j < 6 && #[trigger] xexact(a, d, j) ==> xexact(tree_dealloc(a, p)->Ok_0, XDrv {
                s: kdealloc(d.s, xtag(d, p), true).1,
                ..d
            }, j),
{
    hide(kaccess);
    hide(tree_access);
    assert(tree_access(a, p, true) is Ok);
    assert(tree_dealloc(a, p)->Ok_0 == tree_access(a, p, true)->Ok_0);
    assert(kaccess(d.s, xtag(d, p), true, true).0 == WATCHED_OK);
    assert(kdealloc(d.s, xtag(d, p), true).1 == kaccess(d.s, xtag(d, p), true, true).1);
    lemma_xprel_access(a, d, p, true);
}

/// An exposure keeps the relation.
#[verifier::spinoff_prover]
pub proof fn lemma_xprel_expose(a: AbsState, d: XDrv, pend: u8, p: TPtr)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        kexpose(d.s, xtag(d, p), true).0,
    ensures
        tree_expose(a, p) is Ok,
        xprel(tree_expose(a, p)->Ok_0, XDrv { s: kexpose(d.s, xtag(d, p), true).1, ..d }, pend),
{
    hide(kexpose);
    hide(xsr);
    let tag = xtag(d, p);
    let s2 = kexpose(d.s, tag, true).1;
    let d2 = XDrv { s: s2, ..d };
    lemma_xprel_get(a, d, pend);
    lemma_xstr_get(a, d);
    lemma_expose_ti_step(a, p);
    let b = tree_expose(a, p)->Ok_0;
    // The exposure changes no permission, in the code nor in the tree.
    assert(b.count == a.count && forall|t: nat| t < a.count ==> of_node(#[trigger] b.nodes[t])
        == of_node(a.nodes[t]) && same_shape(b.nodes[t], a.nodes[t])) by {
        match p {
            TPtr::Tag(e) => {
                if e < a.count {
                    lemma_main_sets(a, e, e);
                }
            },
            _ => {},
        }
    }
    assert forall|t: nat| #[trigger] mtag(b, t) == mtag(a, t) by {
        if t < a.count {
            assert(same_shape(b.nodes[t], a.nodes[t]));
        }
    }
    assert forall|j: int| 0 <= j < 6 implies kslot(s2, j) == (WatchedSlot {
        exposed: kslot(s2, j).exposed,
        ..kslot(d.s, j)
    }) by {
        lemma_kexpose_cases_eq(d.s, tag, j);
    }
    lemma_kexpose_cases_eq(d.s, tag, 0);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xperm_j(b, d2, pend, j) by {
        assert(xperm_j(a, d, pend, j));
        let x = kslot(d.s, j);
        let y = kslot(s2, j);
        assert(y == (WatchedSlot { exposed: y.exposed, ..x }));
        if x.chosen {
            assert(xslot_ok(a, d, j));
            let h = d.hold[j];
            assert(of_node(b.nodes[h]) == of_node(a.nodes[h]));
            reveal(xsr);
            assert(slot_node(y) == slot_node(x));
            assert(xno_active(b, h) == xno_active(a, h)) by {
                assert forall|q: nat| #[trigger] mtag(b, q) && unrel(b, q, h) implies b.nodes[q].perm
                    != Perm::Active <==> (mtag(a, q) && unrel(a, q, h) ==> a.nodes[q].perm
                    != Perm::Active) by {
                    if q < a.count {
                        assert(same_shape(b.nodes[q], a.nodes[q]));
                        assert(of_node(b.nodes[q]) == of_node(a.nodes[q]));
                    }
                }
                if xno_active(a, h) {
                    assert forall|q: nat| #[trigger] mtag(b, q) && unrel(b, q, h) implies b.nodes[
                        q].perm != Perm::Active by {
                        assert(same_shape(b.nodes[q], a.nodes[q]));
                        assert(of_node(b.nodes[q]) == of_node(a.nodes[q]));
                        assert(mtag(a, q) && unrel(a, q, h));
                    }
                }
                if xno_active(b, h) {
                    assert forall|q: nat| #[trigger] mtag(a, q) && unrel(a, q, h) implies a.nodes[
                        q].perm != Perm::Active by {
                        assert(same_shape(b.nodes[q], a.nodes[q]));
                        assert(of_node(b.nodes[q]) == of_node(a.nodes[q]));
                        assert(mtag(b, q) && unrel(b, q, h));
                    }
                }
            }
        }
    }
    assert(xw0(b, d2)) by {
        if !s2.any_write {
            assert forall|q: nat| #[trigger] mtag(b, q) && b.nodes[q].perm == Perm::Active implies q
                == 0 by {
                assert(of_node(b.nodes[q]) == of_node(a.nodes[q]));
                assert(mtag(a, q));
            }
        }
    }
    reveal(xprel);
}

/// An exposure changes no node but for its exposure.
pub proof fn lemma_expose_nodes(a: AbsState, p: TPtr)
    ensures
        tree_expose(a, p) is Ok,
        tree_expose(a, p)->Ok_0.count == a.count,
        forall|t: nat| t < a.count ==> of_node(#[trigger] tree_expose(a, p)->Ok_0.nodes[t])
            == of_node(a.nodes[t]) && same_shape(tree_expose(a, p)->Ok_0.nodes[t], a.nodes[t]),
{
    match p {
        TPtr::Tag(e) => {
            if e < a.count {
                lemma_texpose_at(a, e);
            }
        },
        _ => {},
    }
}

/// An exposure keeps every exact slot exact.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xexact_expose(a: AbsState, d: XDrv, p: TPtr)
    requires
        xrel(a, d),
        kexpose(d.s, xtag(d, p), true).0,
    ensures
        forall|j: int|
            0 <= j < 6 && #[trigger] xexact(a, d, j) ==> xexact(tree_expose(a, p)->Ok_0, XDrv {
                s: kexpose(d.s, xtag(d, p), true).1,
                ..d
            }, j),
{
    hide(kexpose);
    hide(tree_expose);
    let tag = xtag(d, p);
    let s2 = kexpose(d.s, tag, true).1;
    let d2 = XDrv { s: s2, ..d };
    lemma_xstr_get(a, d);
    lemma_expose_nodes(a, p);
    let b = tree_expose(a, p)->Ok_0;
    assert forall|j: int| 0 <= j < 6 && #[trigger] xexact(a, d, j) implies xexact(b, d2, j) by {
        lemma_kexpose_cases_eq(d.s, tag, j);
        let x = kslot(d.s, j);
        let y = kslot(s2, j);
        assert(y == (WatchedSlot { exposed: y.exposed, ..x }));
        if x.chosen {
            assert(xslot_ok(a, d, j));
            assert(of_node(b.nodes[d.hold[j]]) == of_node(a.nodes[d.hold[j]]));
            assert(slot_node(y) == slot_node(x));
        }
    }
}

/// `kexpose_slots` on slot `j`.
pub proof fn lemma_kexpose_slots_j(s: KState, b: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        kslot(kexpose_slots(s, b), j) == kexpose_slot(kslot(s, j), b),
        kexpose_slots(s, b).any_write == s.any_write,
        kexpose_slots(s, b).cell == s.cell,
{
    hide(kexpose_slot);
}

pub proof fn lemma_kexpose_case_other2(s: KState, tag: u8)
    requires
        (tag < 0x40u8 && tag != 0) || (0xC0u8 <= tag <= 0xCDu8) || (0x80u8 <= tag < 0xC0u8
            && !kcell_mark_first(s, tag)),
    ensures
        kexpose(s, tag, true).1 == s || kexpose(s, tag, true).1 == (KState { many_exposed: true, ..s }),
{
    hide(kslot_of);
    assert(((tag < 0x40u8 && tag != 0) || (0xC0u8 <= tag <= 0xCDu8)) ==> tag >> 6u8 != 2u8)
        by (bit_vector);
}

/// Two states with the same slots.
pub proof fn lemma_kslot_same_slots(s: KState, s2: KState, j: int)
    requires
        0 <= j < 6,
        s2.w == s.w && s2.t == s.t && s2.e1 == s.e1 && s2.e2 == s.e2 && s2.e3 == s.e3 && s2.e4
            == s.e4,
    ensures
        kslot(s2, j) == kslot(s, j),
{
}

/// `kexpose` changes only the slots' `exposed` and the flags.
#[verifier::spinoff_prover]
pub proof fn lemma_kexpose_cases_eq(s: KState, tag: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        kslot(kexpose(s, tag, true).1, j) == (WatchedSlot {
            exposed: kslot(kexpose(s, tag, true).1, j).exposed,
            ..kslot(s, j)
        }),
        kexpose(s, tag, true).1.any_write == s.any_write,
        kexpose(s, tag, true).1.cell == s.cell,
{
    hide(kexpose);
    hide(kexpose_slots);
    hide(kexpose_slot);
    hide(kslot);
    hide(kcell_mark_first);
    hide(kslot_of);
    let s2 = kexpose(s, tag, true).1;
    if tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG {
        lemma_kexpose_case_none(s, tag);
    } else if tag > 0xCD {
        lemma_kexpose_case_unknown(s, tag);
        lemma_kslot_same_slots(s, s2, j);
    } else if tag == 0 {
        lemma_kexpose_case_root(s);
        lemma_kslot_same_slots(s, s2, j);
    } else if 0x40u8 <= tag < 0x80u8 {
        lemma_kexpose_case_slot(s, tag);
        lemma_kexpose_slots_j(s, kbelow(tag), j);
        reveal(kexpose_slot);
    } else if 0x80u8 <= tag < 0xC0u8 && kcell_mark_first(s, tag) {
        lemma_kexpose_case_cell(s, tag);
        lemma_kslot_same_slots(s, s2, j);
    } else {
        lemma_kexpose_case_other2(s, tag);
        lemma_kslot_same_slots(s, s2, j);
    }
}

/// A slot the retag fills has the new tag's node, and no flag.
pub proof fn lemma_xsr_fill(x: WatchedSlot, g: Retag, anc: u8, tree: u8, after: bool)
    requires
        !new_is_cell(g),
    ensures
        ({
            let y = fill_fn(x, true, anc, tree, g.covers, g_interior(g), g.is_shared,
                g.is_protected, g.is_strong, after);
            &&& xsr(y, new_wnode(g), tree == 0, false)
            &&& y.since_write
            &&& y.after_write == after
            &&& !y.maybe_disabled
            &&& y.chosen && y.tree == tree
        }),
{
    lemma_slot_fill(x, g, anc, tree, after);
    reveal(fill_fn);
}

/// The tree after a retag: the old tags unchanged, the new one not Active.
pub proof fn lemma_new_tag_tree(a: AbsState, p: TPtr, g: Retag)
    requires
        ti(a),
    ensures
        ({
            let b = tree_new_tag(a, p, g);
            &&& b.count == a.count || b.count == a.count + 1
            &&& forall|t: nat| t < a.count ==> #[trigger] b.nodes[t] == a.nodes[t]
            &&& b.count == a.count + 1 ==> b.nodes[a.count as nat].perm != Perm::Active
            &&& b.count == a.count + 1 ==> b.nodes[a.count as nat].cell == new_is_cell(g)
            &&& b.count == a.count + 1 && !new_is_cell(g) ==> of_node(b.nodes[a.count as nat])
                == new_wnode(g)
            &&& b.count == a.count + 1 ==> forall|t: nat| t < a.count ==> !(#[trigger] b.nodes[
                t].ancestors.contains(a.count))
        }),
{
    let b = tree_new_tag(a, p, g);
    match p {
        TPtr::Tag(q) => {
            if q < a.count {
                lemma_add_node_ti_shape(a, Some(q), g);
            }
        },
        TPtr::Int => {
            if !new_is_cell(g) {
                lemma_add_node_ti_shape(a, None, g);
            }
        },
        TPtr::Unknown => {},
    }
    if b.count == a.count + 1 {
        assert forall|t: nat| t < a.count implies !(#[trigger] b.nodes[t].ancestors.contains(
            a.count)) by {
            reveal(ti);
        }
    }
}

/// A slot the retag does not fill keeps its relation.
pub proof fn lemma_xperm_keep_retag(a: AbsState, b: AbsState, d: XDrv, d2: XDrv, pend: u8, j: int)
    requires
        xrel(a, d),
        xperm_j(a, d, pend, j),
        0 <= j < 6,
        kslot(d2.s, j) == kslot(d.s, j),
        d2.hold[j] == d.hold[j],
        b.count == a.count || b.count == a.count + 1,
        forall|t: nat| t < a.count ==> #[trigger] b.nodes[t] == a.nodes[t],
        b.count == a.count + 1 ==> b.nodes[a.count as nat].perm != Perm::Active,
        b.count == a.count + 1 ==> forall|t: nat| t < a.count ==> !(#[trigger] b.nodes[
            t].ancestors.contains(a.count)),
        (d2.s.cell & kbit(j) == 0u8) == (d.s.cell & kbit(j) == 0u8),
    ensures
        xperm_j(b, d2, pend, j),
{
    hide(xsr);
    lemma_xstr_get(a, d);
    let x = kslot(d.s, j);
    if x.chosen {
        assert(xslot_ok(a, d, j));
        let h = d.hold[j];
        assert(b.nodes[h] == a.nodes[h]);
        if xno_active(a, h) {
            assert forall|q: nat| #[trigger] mtag(b, q) && unrel(b, q, h) implies b.nodes[q].perm
                != Perm::Active by {
                if q < a.count {
                    assert(b.nodes[q] == a.nodes[q]);
                    assert(mtag(a, q) && unrel(a, q, h));
                }
            }
        }
    }
}

/// The slot the retag fills.
pub proof fn lemma_xperm_fill_retag(a: AbsState, b: AbsState, d: XDrv, d2: XDrv, pend: u8, g: Retag,
    anc: u8, tree: u8, j: int)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        0 <= j < 6,
        !kslot(d.s, j).chosen,
        !new_is_cell(g),
        d2.s.cell & kbit(j) == 0u8,
        kslot(d2.s, j) == fill_fn(kslot(d.s, j), true, anc, tree, g.covers, g_interior(g),
            g.is_shared, g.is_protected, g.is_strong, d.s.any_write),
        d2.hold[j] == a.count,
        b.count == a.count + 1,
        forall|t: nat| t < a.count ==> #[trigger] b.nodes[t] == a.nodes[t],
        of_node(b.nodes[a.count as nat]) == new_wnode(g),
        (tree == 0) == b.nodes[a.count as nat].main,
        b.nodes[a.count as nat].main ==> b.nodes[a.count as nat].ancestors.contains(0nat),
        b.nodes[a.count as nat].perm != Perm::Active,
    ensures
        xperm_j(b, d2, pend, j),
{
    hide(xsr);
    lemma_xprel_get(a, d, pend);
    assert(xperm_j(a, d, pend, j));
    let n = a.count;
    lemma_xsr_fill(kslot(d.s, j), g, anc, tree, d.s.any_write);
    let y = kslot(d2.s, j);
    if tree == 0 && !y.after_write {
        assert(!d.s.any_write);
        assert(xw0(a, d));
        assert forall|q: nat| #[trigger] mtag(b, q) && unrel(b, q, n) implies b.nodes[q].perm
            != Perm::Active by {
            if q < a.count {
                assert(b.nodes[q] == a.nodes[q]);
                if a.nodes[q].perm == Perm::Active {
                    assert(mtag(a, q));
                    assert(q == 0);
                    assert(b.nodes[n].ancestors.contains(0nat));
                }
            }
        }
    }
}

/// The new tag's tree, for a retag that fills a slot.
pub proof fn lemma_xnb_fresh_tree(a: AbsState, d: XDrv, p: TPtr, g: Retag, ch: u8)
    requires
        xrel(a, d),
        xpl(d, p, g, ch).fresh,
        xpl(d, p, g, ch).picked != 0u8,
    ensures
        xadds(d, p, g),
        ({
            let b = tree_new_tag(a, p, g);
            let d2 = xnew(ch, d, p, g, xs2(d, p, g, ch));
            &&& b.count == a.count + 1
            &&& xnew_tree_ok(b, d2, a.count, xpl(d, p, g, ch).tree)
        }),
{
    lemma_xstr_get(a, d);
    match p {
        TPtr::Tag(q) => {
            assert(q < d.tags.len());
            assert(xtag_ok(a, d, q));
            lemma_xnb_plan_known(d, p, g, ch);
            lemma_xnb_fresh_known(a, d, q, g, ch);
        },
        TPtr::Int => {
            lemma_xnb_plan_int(d, g, ch);
            lemma_xnb_fresh_int(a, d, g, ch);
        },
        TPtr::Unknown => {},
    }
}

/// One slot after the new tag of a retag.
#[verifier::spinoff_prover]
pub proof fn lemma_xprel_new_tag_j(a: AbsState, d: XDrv, p: TPtr, g: Retag, ch: u8, j: int)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        root_ok(tree_new_tag(a, p, g)),
        0 <= j < 6,
    ensures
        xperm_j(tree_new_tag(a, p, g), xnew(ch, d, p, g, xs2(d, p, g, ch)), 0u8, j),
{
    hide(xsr);
    hide(xperm_j);
    hide(knb_state);
    hide(knb_tag);
    let b = tree_new_tag(a, p, g);
    let pl = xpl(d, p, g, ch);
    let s2 = xs2(d, p, g, ch);
    let d2 = xnew(ch, d, p, g, s2);
    let n = a.count;
    lemma_xstr_get(a, d);
    lemma_xprel_get(a, d, 0u8);
    lemma_new_tag_tree(a, p, g);
    lemma_xnb_picks(d, p, g, ch);
    lemma_xnew_parts(ch, d, p, g, s2);
    lemma_xnb_state(d, p, g, ch, j);
    lemma_kbit_nonzero(0u8, j);
    if kpick(pl, j) {
        lemma_xnb_fresh_tree(a, d, p, g, ch);
        lemma_xnb_cell_ok(d, p, g, ch, d2, b, n, j);
        if pl.is_cell {
            // A `Cell` fills an exposure slot: no flag, no protector.
            reveal(fill_fn);
            reveal(xperm_j);
            assert(kslot(d2.s, j).chosen && d2.s.cell & kbit(j) != 0u8);
        } else {
            assert(pl.interior == g_interior(g));
            lemma_xperm_fill_retag(a, b, d, d2, 0u8, g, pl.anc, pl.tree, j);
        }
    } else {
        lemma_xnb_fill(d, p, g, ch, j);
        assert(xperm_j(a, d, 0u8, j));
        let pk = pl.picked;
        let cm: u8 = if pl.is_cell { 0xFFu8 } else { 0u8 };
        let c0 = d.s.cell;
        let bj = kbit(j);
        assert(pk & bj == 0u8);
        assert((((pk & cm) | (!pk & c0)) & bj) == c0 & bj) by (bit_vector)
            requires
                pk & bj == 0u8,
        ;
        lemma_xperm_keep_retag(a, b, d, d2, 0u8, j);
    }
}

/// The new tag of a retag keeps the relation.
/// A slot whose node the relation fixes (not `maybe_disabled`, no pending conflict) is exact.
pub proof fn lemma_xexact_of_perm(a: AbsState, d: XDrv, pend: u8, j: int)
    requires
        xperm_j(a, d, pend, j),
        kslot(d.s, j).chosen ==> !kslot(d.s, j).maybe_disabled && pend & kbit(j) == 0u8
            && d.s.cell & kbit(j) == 0u8,
    ensures
        xexact(a, d, j),
{
}

/// The new tag of a retag: a slot it fills is exact; the other slots keep their exactness.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_xexact_new_tag_j(a: AbsState, d: XDrv, p: TPtr, g: Retag, ch: u8, j: int)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        root_ok(tree_new_tag(a, p, g)),
        0 <= j < 6,
        kpick(xpl(d, p, g, ch), j) ==> !xpl(d, p, g, ch).is_cell,
        kpick(xpl(d, p, g, ch), j) || xexact(a, d, j),
    ensures
        xexact(tree_new_tag(a, p, g), xnew(ch, d, p, g, xs2(d, p, g, ch)), j),
{
    hide(xsr);
    hide(xperm_j);
    hide(knb_state);
    hide(knb_tag);
    let b = tree_new_tag(a, p, g);
    let pl = xpl(d, p, g, ch);
    let s2 = xs2(d, p, g, ch);
    let d2 = xnew(ch, d, p, g, s2);
    lemma_xstr_get(a, d);
    lemma_new_tag_tree(a, p, g);
    lemma_xnb_picks(d, p, g, ch);
    lemma_xnew_parts(ch, d, p, g, s2);
    lemma_xnb_state(d, p, g, ch, j);
    lemma_xprel_new_tag_j(a, d, p, g, ch, j);
    lemma_kbit_nonzero(0u8, j);
    reveal(fill_fn);
    if kpick(pl, j) {
        assert(!kslot(s2, j).maybe_disabled);
        lemma_xnb_fresh_tree(a, d, p, g, ch);
        lemma_xnb_cell_ok(d, p, g, ch, d2, b, a.count, j);
        assert(d2.s.cell & kbit(j) == 0u8);
        reveal(xperm_j);
        lemma_xexact_of_perm(b, d2, 0u8, j);
    } else {
        let x = kslot(d.s, j);
        assert(kslot(s2, j) == x);
        if x.chosen {
            assert(xslot_ok(a, d, j));
            assert(b.nodes[d.hold[j]] == a.nodes[d.hold[j]]);
        }
    }
}

pub proof fn lemma_xprel_new_tag(a: AbsState, d: XDrv, p: TPtr, g: Retag, ch: u8)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        root_ok(tree_new_tag(a, p, g)),
    ensures
        xprel(tree_new_tag(a, p, g), xnew(ch, d, p, g, xs2(d, p, g, ch)), 0u8),
        forall|j: int|
            0 <= j < 6 && #[trigger] xexact(a, d, j) && (kslot(d.s, j).chosen || j < 2)
                ==> xexact(tree_new_tag(a, p, g), xnew(ch, d, p, g, xs2(d, p, g, ch)), j),
        forall|j: int|
            0 <= j < 6 && #[trigger] kpick(xpl(d, p, g, ch), j) && !xpl(d, p, g, ch).is_cell
                ==> xexact(tree_new_tag(a, p, g), xnew(ch, d, p, g, xs2(d, p, g, ch)), j),
{
    hide(xperm_j);
    hide(knb_state);
    hide(knb_tag);
    let b = tree_new_tag(a, p, g);
    let s2 = xs2(d, p, g, ch);
    let d2 = xnew(ch, d, p, g, s2);
    lemma_xstr_get(a, d);
    lemma_xprel_get(a, d, 0u8);
    lemma_new_tag_tree(a, p, g);
    lemma_xnew_parts(ch, d, p, g, s2);
    lemma_xnb_state(d, p, g, ch, 0);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xperm_j(b, d2, 0u8, j) by {
        lemma_xprel_new_tag_j(a, d, p, g, ch, j);
    }
    lemma_xnb_picks(d, p, g, ch);
    assert forall|j: int| 0 <= j < 6 && #[trigger] xexact(a, d, j) && (kslot(d.s, j).chosen || j
        < 2) implies xexact(b, d2, j) by {
        lemma_xexact_new_tag_j(a, d, p, g, ch, j);
    }
    assert forall|j: int| 0 <= j < 6 && #[trigger] kpick(xpl(d, p, g, ch), j) && !xpl(d, p, g,
        ch).is_cell implies xexact(b, d2, j) by {
        lemma_xexact_new_tag_j(a, d, p, g, ch, j);
    }
    assert(xw0(b, d2)) by {
        if !s2.any_write {
            assert(xw0(a, d));
            assert forall|q: nat| #[trigger] mtag(b, q) && b.nodes[q].perm == Perm::Active implies q
                == 0 by {
                if q < a.count {
                    assert(mtag(a, q));
                }
            }
        }
    }
    reveal(xprel);
}

// ---------------------------------------------------------------------------------------------
// Protector ends
// ---------------------------------------------------------------------------------------------

/// The end access of `t`, for one tag `h`: what it does to `h`'s node.
pub proof fn lemma_end_slot_change(a: AbsState, t: nat, h: nat)
    requires
        ti(a),
        fact1(a),
        fact2(a),
        t < a.count,
        end_cond(a.nodes[t]),
        a.nodes[t].main,
        tapply(a, local_set(a, t), end_foreign(a, t), a.nodes[t].perm == Perm::Active) is Some,
        h < a.count,
        !a.nodes[h].cell,
    ensures
        ({
            let k = a.nodes[t].perm == Perm::Active;
            let b = tapply(a, local_set(a, t), end_foreign(a, t), k)->Some_0;
            let n = of_node(a.nodes[h]);
            let n2 = of_node(b.nodes[h]);
            &&& wn_ok(n2) && !n2.cell
            &&& n2.protected == n.protected && n2.strong == n.strong && n2.initialized
                == n.initialized
            &&& same_place(b.nodes[h], a.nodes[h])
            &&& (a.nodes[h].ancestors.contains(t) || a.nodes[t].ancestors.contains(h)) ==> n2 == n
            &&& a.nodes[h].main ==> {
                ||| n2 == n
                ||| k && n2.perm == Perm::Disabled && !n.initialized && n.perm != Perm::Disabled
                    && !res_im(n.perm) && unrel(a, t, h)
                ||| !k && n.protected && resv0(n.perm) && n2.perm == (Perm::Reserved {
                    conflicted: true,
                    interior: false,
                }) && unrel(a, t, h)
            }
            &&& !a.nodes[h].main ==> n2 == n || (dmg_le(n, n2) && (n.perm == Perm::Disabled
                || res_im(n.perm) ==> n2 == n))
        }),
{
    let k = a.nodes[t].perm == Perm::Active;
    let l = local_set(a, t);
    let f = end_foreign(a, t);
    lemma_xtree_step(a, l, f, k, h);
    let b = tapply(a, l, f, k)->Some_0;
    let n = of_node(a.nodes[h]);
    let n2 = of_node(b.nodes[h]);
    lemma_ti_node(a, h);
    lemma_ti_node(a, t);
    let kh = kof(l, f, h);
    lemma_kstep_facts(n, kh, k);
    lemma_kstep_resv(n, kh, k);
    match kh {
        K::L => lemma_ok_local(n, k),
        K::F => lemma_ok_foreign(n, k),
        K::N => {},
    }
    reveal(end_foreign);
    if a.nodes[t].ancestors.contains(h) {
        assert(l.contains(h));
        if h == t {
            lemma_end_self_noop(n);
        } else {
            reveal(ti);
            assert(anc_ok(of_node(a.nodes[t]), of_node(a.nodes[h])));
            lemma_end_local_noop(of_node(a.nodes[t]), n);
        }
    } else if a.nodes[h].ancestors.contains(t) {
        assert(desc_of(a, t, h));
        assert(!l.contains(h) && !f.contains(h));
    }
    if a.nodes[h].main {
        if !a.nodes[t].ancestors.contains(h) && !a.nodes[h].ancestors.contains(t) {
            assert(mtag(a, h) && unrel(a, t, h));
            theorem_skipped_end(a, t, h);
        }
    } else {
        if kh is F {
            lemma_dmg_refl(n);
            lemma_dmg_skip(n, n, k);
            assert(kstep(n, K::F, k) == w_foreign(n, k));
        }
    }
}

/// A protector end access makes no tag Active: a local write reaches only ancestors of an
/// Active protected tag, which are Active already.
pub proof fn lemma_end_no_new_active(a: AbsState, t: nat, q: nat)
    requires
        ti(a),
        t < a.count,
        end_cond(a.nodes[t]),
        tapply(a, local_set(a, t), end_foreign(a, t), a.nodes[t].perm == Perm::Active) is Some,
        q < a.count,
    ensures
        tapply(a, local_set(a, t), end_foreign(a, t), a.nodes[t].perm == Perm::Active)->Some_0.nodes[
            q].perm == Perm::Active ==> a.nodes[q].perm == Perm::Active,
{
    let k = a.nodes[t].perm == Perm::Active;
    let l = local_set(a, t);
    let f = end_foreign(a, t);
    lemma_xtree_step(a, l, f, k, q);
    lemma_ti_node(a, q);
    let n = of_node(a.nodes[q]);
    let kq = kof(l, f, q);
    lemma_kstep_facts(n, kq, k);
    if kq is L && k {
        assert(a.nodes[t].ancestors.contains(q));
        if q != t {
            reveal(ti);
            assert(!a.nodes[q].cell);
            assert(anc_ok(of_node(a.nodes[t]), of_node(a.nodes[q])));
        }
    }
}

/// The newly pending slots of a skipped end: slots of the allocation's tree whose node became
/// conflicted.
pub open spec fn xnewp(a: AbsState, b: AbsState, d: XDrv, j: int) -> bool {
    &&& kslot(d.s, j).chosen
    &&& kslot(d.s, j).tree == 0
    &&& of_node(b.nodes[d.hold[j]]) != of_node(a.nodes[d.hold[j]])
    &&& b.nodes[d.hold[j]].perm matches Perm::Reserved { .. }
}

pub open spec fn xnewpend(a: AbsState, b: AbsState, d: XDrv) -> u8 {
    m6(xnewp(a, b, d, 0), xnewp(a, b, d, 1), xnewp(a, b, d, 2), xnewp(a, b, d, 3), xnewp(a, b, d, 4),
        xnewp(a, b, d, 5))
}

pub proof fn lemma_xnewpend_j(a: AbsState, b: AbsState, d: XDrv, pend: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        ((pend | xnewpend(a, b, d)) & kbit(j) != 0u8) == (pend & kbit(j) != 0u8 || xnewp(a, b, d, j)),
        xnewpend(a, b, d) < 64,
        pend < 64 ==> pend | xnewpend(a, b, d) < 64,
{
    lemma_m6_kbit(xnewp(a, b, d, 0), xnewp(a, b, d, 1), xnewp(a, b, d, 2), xnewp(a, b, d, 3),
        xnewp(a, b, d, 4), xnewp(a, b, d, 5), j);
    lemma_m6_bit6(xnewp(a, b, d, 0), xnewp(a, b, d, 1), xnewp(a, b, d, 2), xnewp(a, b, d, 3),
        xnewp(a, b, d, 4), xnewp(a, b, d, 5));
    lemma_or_bits(pend, xnewpend(a, b, d), j);
    let m = xnewpend(a, b, d);
    assert(pend < 64 ==> pend | m < 64) by (bit_vector)
        requires
            m < 64,
    ;
}

/// `kend_skip` on slot `j`.
pub proof fn lemma_kend_skip_j(s: KState, c: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        ({
            let p = kend_plan(s, c);
            kslot(kend_skip(s, c), j) == kskip_slot(kslot(s, j), p.skipped && s.cell & kbit(j)
                == 0u8, p.below & kbit(j) != 0u8, p.wild_slots & kbit(j) != 0u8)
        }),
        kend_skip(s, c).any_write == s.any_write,
        kend_skip(s, c).cell == s.cell,
{
    hide(kskip_slot);
    hide(kend_plan);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
}

/// The wildcard slots of `kend_plan`, slot by slot.
pub proof fn lemma_kwild_slots_j(a: AbsState, d: XDrv, j: int)
    requires
        xrel(a, d),
        0 <= j < 6,
        kslot(d.s, j).chosen,
    ensures
        (kwild_slots(d.s) & kbit(j) != 0u8) == (kslot(d.s, j).tree != 0),
{
    lemma_xstr_get(a, d);
    assert(xslot_ok(a, d, j));
    lemma_kmasks_j(d.s, j);
    lemma_ktree_slots_j(d.s, 0, j);
    lemma_andnot_bits6(kchosen(d.s), ktree_slots(d.s, 0), j);
    lemma_kbit_nonzero(0u8, j);
}

/// The facts a skipped end needs about a filled slot: `t`'s code tag and the slot's tag.
pub proof fn lemma_xskip_facts(a: AbsState, d: XDrv, t: nat, j: int)
    requires
        xrel(a, d),
        t < a.count,
        end_cond(a.nodes[t]),
        a.nodes[t].main,
        0 <= j < 6,
        kslot(d.s, j).chosen,
        d.s.cell & kbit(j) == 0u8,
    ensures
        ({
            let pl = kend_plan(d.s, d.tags[t as int]);
            let h = d.hold[j];
            &&& h < a.count && !a.nodes[h].cell
            &&& (kslot(d.s, j).tree == 0) == a.nodes[h].main
            &&& (pl.below & kbit(j) != 0u8) == a.nodes[t].ancestors.contains(h)
            &&& (pl.wild_slots & kbit(j) != 0u8) == (kslot(d.s, j).tree != 0)
        }),
{
    hide(kend_plan);
    lemma_xstr_get(a, d);
    assert(xslot_ok(a, d, j));
    lemma_kwild_slots_j(a, d, j);
    let c = d.tags[t as int];
    assert(xtag_ok(a, d, t));
    lemma_main_sets(a, t, t);
    lemma_ti_node(a, t);
    assert(eff(a, t) == t);
    assert(c <= 0xCDu8) by {
        if c == WATCHED_UNKNOWN_TAG {
            assert(!a.nodes[t].main);
        }
    }
    reveal(kend_plan);
}

/// The tree's invariants, from the structure.
pub proof fn lemma_xstr_ti(a: AbsState, d: XDrv)
    requires
        xstr(a, d),
    ensures
        ti(a),
        root_ok(a),
        d.tags.len() == a.count,
{
    lemma_xstr_get(a, d);
}

/// What a skipped end access does to a slot's tag, as `lemma_end_slot_change` gives it.
pub open spec fn xchg(n: WNode, n2: WNode, main: bool, k: bool, unrelated: bool) -> bool {
    &&& wn_ok(n2) && !n2.cell
    &&& n2.protected == n.protected && n2.strong == n.strong && n2.initialized == n.initialized
    &&& main ==> {
        ||| n2 == n
        ||| k && n2.perm == Perm::Disabled && !n.initialized && n.perm != Perm::Disabled && !res_im(
            n.perm) && unrelated
        ||| !k && n.protected && resv0(n.perm) && n2.perm == (Perm::Reserved {
            conflicted: true,
            interior: false,
        }) && unrelated
    }
    &&& !main ==> n2 == n || (dmg_le(n, n2) && (n.perm == Perm::Disabled || res_im(n.perm) ==> n2
        == n))
}

/// A filled slot's node after a skipped end, from the change of its tag.
pub proof fn lemma_xsr_skip_chg(x: WatchedSlot, n: WNode, n2: WNode, main: bool, pend: bool,
    skipped: bool, above: bool, wild: bool, k: bool, unrelated: bool, noact: bool)
    requires
        xsr(x, n, main, pend),
        x.chosen,
        xchg(n, n2, main, k, unrelated),
        wild == !main,
        skipped,
        unrelated ==> !above,
        k && unrelated ==> !noact,
        main && !x.since_write ==> wsafe(n),
        main && !x.after_write ==> wsafe(n) || noact,
    ensures
        ({
            let y = kskip_slot(x, skipped, above, wild);
            &&& xsr(y, n2, main, pend || (main && n2 != n && (n2.perm matches Perm::Reserved { .. })))
            &&& y.since_write == x.since_write && y.after_write == x.after_write
            &&& y.tree == x.tree && y.chosen == x.chosen
        }),
{
    let ok5 = x.since_write && x.after_write;
    if main && n2 != n && n2.perm == Perm::Disabled {
        assert(!wsafe(n));
    }
    lemma_xsr_skip(x, n, n2, main, pend, skipped, above, wild, ok5);
}

/// A filled slot's node after a skipped end.
#[verifier::spinoff_prover]
pub proof fn lemma_xprel_skip_sr(a: AbsState, d: XDrv, pend: u8, t: nat, j: int)
    requires
        xrel(a, d),
        xperm_j(a, d, pend, j),
        fact1(a),
        fact2(a),
        t < a.count,
        end_cond(a.nodes[t]),
        a.nodes[t].main,
        tapply(a, local_set(a, t), end_foreign(a, t), a.nodes[t].perm == Perm::Active) is Some,
        kend_plan(d.s, d.tags[t as int]).skipped,
        0 <= j < 6,
        kslot(d.s, j).chosen,
        d.s.cell & kbit(j) == 0u8,
    ensures
        ({
            let b = tapply(a, local_set(a, t), end_foreign(a, t), a.nodes[t].perm
                == Perm::Active)->Some_0;
            let h = d.hold[j];
            let x = kslot(d.s, j);
            let pl = kend_plan(d.s, d.tags[t as int]);
            let y = kskip_slot(x, pl.skipped, pl.below & kbit(j) != 0u8, pl.wild_slots & kbit(j)
                != 0u8);
            let n = of_node(a.nodes[h]);
            let n2 = of_node(b.nodes[h]);
            &&& xsr(y, n2, x.tree == 0, pend & kbit(j) != 0u8 || (x.tree == 0 && n2 != n && (
            n2.perm matches Perm::Reserved { .. })))
            &&& y.since_write == x.since_write && y.after_write == x.after_write
            &&& y.tree == x.tree && y.chosen == x.chosen
        }),
{
    hide(xsr);
    hide(kend_plan);
    hide(kskip_slot);
    lemma_xstr_ti(a, d);
    let c = d.tags[t as int];
    let k = a.nodes[t].perm == Perm::Active;
    let b = tapply(a, local_set(a, t), end_foreign(a, t), k)->Some_0;
    let pl = kend_plan(d.s, c);
    let x = kslot(d.s, j);
    let h = d.hold[j];
    let n = of_node(a.nodes[h]);
    let n2 = of_node(b.nodes[h]);
    let main = x.tree == 0;
    lemma_xskip_facts(a, d, t, j);
    lemma_end_slot_change(a, t, h);
    let unrelated = unrel(a, t, h);
    let noact = xno_active(a, h);
    assert(xchg(n, n2, main, k, unrelated));
    if unrelated {
        assert(!a.nodes[t].ancestors.contains(h));
    }
    if k && unrelated {
        assert(mtag(a, t) && unrel(a, t, h) ==> unrel(a, h, t));
        assert(mtag(a, t));
        assert(!noact);
    }
    lemma_xsr_skip_chg(x, n, n2, main, pend & kbit(j) != 0u8, pl.skipped, pl.below & kbit(j) != 0u8,
        pl.wild_slots & kbit(j) != 0u8, k, unrelated, noact);
}

/// A filled slot's skipped-end flags after a skipped end.
pub proof fn lemma_xprel_skip_flags(a: AbsState, d: XDrv, pend: u8, t: nat, j: int)
    requires
        xrel(a, d),
        xperm_j(a, d, pend, j),
        fact1(a),
        fact2(a),
        t < a.count,
        end_cond(a.nodes[t]),
        a.nodes[t].main,
        tapply(a, local_set(a, t), end_foreign(a, t), a.nodes[t].perm == Perm::Active) is Some,
        0 <= j < 6,
        kslot(d.s, j).chosen,
        d.s.cell & kbit(j) == 0u8,
        kslot(d.s, j).tree == 0,
    ensures
        ({
            let b = tapply(a, local_set(a, t), end_foreign(a, t), a.nodes[t].perm
                == Perm::Active)->Some_0;
            let h = d.hold[j];
            let x = kslot(d.s, j);
            &&& !x.since_write ==> wsafe(of_node(b.nodes[h]))
            &&& !x.after_write ==> wsafe(of_node(b.nodes[h])) || xno_active(b, h)
        }),
{
    hide(xsr);
    let k = a.nodes[t].perm == Perm::Active;
    let b = tapply(a, local_set(a, t), end_foreign(a, t), k)->Some_0;
    let x = kslot(d.s, j);
    let h = d.hold[j];
    let n = of_node(a.nodes[h]);
    let n2 = of_node(b.nodes[h]);
    lemma_xstr_get(a, d);
    assert(xslot_ok(a, d, j));
    lemma_end_slot_change(a, t, h);
    lemma_ti_node(a, h);
    if wsafe(n) && n2 != n && n2.perm != Perm::Disabled {
        assert(n.protected && resv0(n.perm));
        assert(!res_im(n.perm));
        assert(n.perm != Perm::Disabled);
        assert(n.initialized);
        assert(n2.initialized);
    }
    if !x.after_write && !wsafe(n2) {
        assert(!wsafe(n));
        assert(xno_active(a, h));
        lemma_tapply(a, local_set(a, t), end_foreign(a, t), k);
        assert forall|q: nat| #[trigger] mtag(b, q) && unrel(b, q, h) implies b.nodes[q].perm
            != Perm::Active by {
            assert(q < a.count);
            lemma_xtree_step(a, local_set(a, t), end_foreign(a, t), k, q);
            assert(same_place(b.nodes[q], a.nodes[q]));
            assert(mtag(a, q) && unrel(a, q, h));
            lemma_end_no_new_active(a, t, q);
        }
    }
}

/// One slot after a protector end the code skips: the bookkeeping of `kend_skip` against the
/// tree's end access (theorem 10, the skipped-end flags, a new pending conflict).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xprel_skip_j(a: AbsState, d: XDrv, pend: u8, t: nat, j: int)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        fact1(a),
        fact2(a),
        fact3(a),
        t < a.count,
        end_cond(a.nodes[t]),
        a.nodes[t].main,
        tapply(a, local_set(a, t), end_foreign(a, t), a.nodes[t].perm == Perm::Active) is Some,
        kend_plan(d.s, d.tags[t as int]).skipped,
        0 <= j < 6,
    ensures
        ({
            let b = tapply(a, local_set(a, t), end_foreign(a, t), a.nodes[t].perm
                == Perm::Active)->Some_0;
            let d1 = XDrv { s: kend_skip(d.s, d.tags[t as int]), ..d };
            &&& xperm_j(b, d1, pend | xnewpend(a, b, d), j)
            &&& xnewp(a, b, d, j) ==> t < d.hold[j] && a.nodes[d.hold[j]].protected
        }),
{
    hide(xsr);
    hide(kskip_slot);
    hide(kend_skip);
    hide(kend_plan);
    let c = d.tags[t as int];
    let k = a.nodes[t].perm == Perm::Active;
    let b = tapply(a, local_set(a, t), end_foreign(a, t), k)->Some_0;
    let s1 = kend_skip(d.s, c);
    let x = kslot(d.s, j);
    lemma_kend_skip_j(d.s, c, j);
    lemma_xnewpend_j(a, b, d, pend, j);
    lemma_xprel_get(a, d, pend);
    assert(xperm_j(a, d, pend, j));
    if x.chosen && d.s.cell & kbit(j) != 0u8 {
        // A `Cell` slot: no bookkeeping, and the end access does not reach its tag.
        reveal(kskip_slot);
        lemma_kbit_nonzero(0u8, j);
        lemma_xstr_get(a, d);
        assert(xslot_ok(a, d, j));
        let h = d.hold[j];
        lemma_tapply(a, local_set(a, t), end_foreign(a, t), k);
        reveal(end_foreign);
        assert(apply_step(a, local_set(a, t), end_foreign(a, t), h, k) == Some(a.nodes[h]));
        assert(!xnewp(a, b, d, j));
    } else if x.chosen {
        lemma_xprel_skip_sr(a, d, pend, t, j);
        if x.tree == 0 {
            lemma_xprel_skip_flags(a, d, pend, t, j);
        }
        if xnewp(a, b, d, j) {
            let h = d.hold[j];
            lemma_xstr_get(a, d);
            assert(xslot_ok(a, d, j));
            lemma_end_slot_change(a, t, h);
            assert(mtag(a, t) && mtag(a, h) && unrel(a, t, h));
            assert(a.nodes[t].protected && a.nodes[t].initialized);
        }
    } else {
        reveal(kskip_slot);
        lemma_kbit_nonzero(0u8, j);
    }
}

/// A protector end the code skips, all slots.
pub proof fn lemma_xprel_skip(a: AbsState, d: XDrv, pend: u8, t: nat)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        fact1(a),
        fact2(a),
        fact3(a),
        t < a.count,
        end_cond(a.nodes[t]),
        a.nodes[t].main,
        tapply(a, local_set(a, t), end_foreign(a, t), a.nodes[t].perm == Perm::Active) is Some,
        kend_plan(d.s, d.tags[t as int]).skipped,
    ensures
        ({
            let b = tapply(a, local_set(a, t), end_foreign(a, t), a.nodes[t].perm
                == Perm::Active)->Some_0;
            let d1 = XDrv { s: kend_skip(d.s, d.tags[t as int]), ..d };
            &&& xprel(b, d1, pend | xnewpend(a, b, d))
            &&& forall|j: int|
                0 <= j < 6 && #[trigger] xnewp(a, b, d, j) ==> t < d.hold[j] && a.nodes[
                    d.hold[j]].protected
        }),
{
    hide(xperm_j);
    hide(kend_skip);
    let c = d.tags[t as int];
    let k = a.nodes[t].perm == Perm::Active;
    let b = tapply(a, local_set(a, t), end_foreign(a, t), k)->Some_0;
    let d1 = XDrv { s: kend_skip(d.s, c), ..d };
    let p2 = pend | xnewpend(a, b, d);
    lemma_xprel_get(a, d, pend);
    lemma_xstr_ti(a, d);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xperm_j(b, d1, p2, j) && (xnewp(a, b, d, j)
        ==> t < d.hold[j] && a.nodes[d.hold[j]].protected) by {
        lemma_xprel_skip_j(a, d, pend, t, j);
    }
    lemma_kend_skip_j(d.s, c, 0);
    lemma_xnewpend_j(a, b, d, pend, 0);
    lemma_tapply(a, local_set(a, t), end_foreign(a, t), k);
    assert(xw0(b, d1)) by {
        if !d1.s.any_write {
            assert(xw0(a, d));
            assert forall|q: nat| #[trigger] mtag(b, q) && b.nodes[q].perm == Perm::Active implies q
                == 0 by {
                assert(same_place(b.nodes[q], a.nodes[q]));
                lemma_end_no_new_active(a, t, q);
                assert(mtag(a, q));
            }
        }
    }
    assert forall|j: int| 0 <= j < 6 && #[trigger] xnewp(a, b, d, j) implies t < d.hold[j]
        && a.nodes[d.hold[j]].protected by {
        lemma_xprel_skip_j(a, d, pend, t, j);
    }
    reveal(xprel);
}

/// `kunprotect` on slot `j`.
pub proof fn lemma_kunprotect_j(s: KState, ends: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        kslot(kunprotect(s, ends), j) == unprotect_fn(kslot(s, j), ends & kbit(j) != 0u8),
        kunprotect(s, ends).any_write == s.any_write,
        kunprotect(s, ends).cell == s.cell,
{
    hide(unprotect_fn);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
}

/// A filled slot without a `Cell` after the unprotect of a protector end.
#[verifier::spinoff_prover]
pub proof fn lemma_xprel_unprotect_slot(a: AbsState, d: XDrv, pend: u8, t: nat, ends: u8, j: int)
    requires
        xstr(a, d),
        xperm_j(a, d, pend, j),
        t < a.count,
        0 <= j < 6,
        kslot(d.s, j).chosen,
        d.s.cell & kbit(j) == 0u8,
        ((ends & kbit(j)) != 0u8) == (d.hold[j] == t),
    ensures
        xperm_j(set_node(a, t, unprotect(a.nodes[t])), XDrv { s: kunprotect(d.s, ends), ..d },
            pend & !ends, j),
{
    hide(xsr);
    hide(unprotect_fn);
    let b = set_node(a, t, unprotect(a.nodes[t]));
    let d2 = XDrv { s: kunprotect(d.s, ends), ..d };
    lemma_xstr_slot(a, d, j);
    lemma_of_unprotect(a.nodes[t]);
    assert forall|q: nat| #[trigger] mtag(b, q) == mtag(a, q) by {}
    lemma_kunprotect_j(d.s, ends, j);
    lemma_andnot_bits6(pend, ends, j);
    let x = kslot(d.s, j);
    let h = d.hold[j];
    let n = of_node(a.nodes[h]);
    if ends & kbit(j) != 0u8 {
        assert(h == t);
        lemma_xsr_unprotect(x, n, x.tree == 0, pend & kbit(j) != 0u8);
        assert(of_node(b.nodes[h]) == w_unprotect(n));
        reveal(unprotect_fn);
        lemma_ti_node(a, h);
        lemma_ok_unprotect(n);
    } else {
        assert(h != t);
        assert(b.nodes[h] == a.nodes[h]);
        reveal(unprotect_fn);
        assert(unprotect_fn(x, false) == x);
    }
    reveal(unprotect_fn);
    if xno_active(a, h) {
        assert forall|q: nat| #[trigger] mtag(b, q) && unrel(b, q, h) implies b.nodes[q].perm
            != Perm::Active by {
            assert(mtag(a, q) && unrel(a, q, h));
        }
    }
}

/// One slot after the unprotect of a protector end.
#[verifier::spinoff_prover]
pub proof fn lemma_xprel_unprotect_j(a: AbsState, d: XDrv, pend: u8, t: nat, ends: u8, j: int)
    requires
        xstr(a, d),
        xperm_j(a, d, pend, j),
        t < a.count,
        forall|j: int|
            0 <= j < 6 ==> ((ends & #[trigger] kbit(j)) != 0u8) == (kslot(d.s, j).chosen && d.hold[j]
                == t),
        0 <= j < 6,
    ensures
        xperm_j(set_node(a, t, unprotect(a.nodes[t])), XDrv { s: kunprotect(d.s, ends), ..d },
            pend & !ends, j),
{
    hide(unprotect_fn);
    hide(xsr);
    lemma_kunprotect_j(d.s, ends, j);
    lemma_andnot_bits6(pend, ends, j);
    let x = kslot(d.s, j);
    if x.chosen && d.s.cell & kbit(j) == 0u8 {
        lemma_xprel_unprotect_slot(a, d, pend, t, ends, j);
    } else {
        // A `Cell` slot or an empty one: it stays unprotected and without flags.
        if x.chosen {
            lemma_slot_unprotect(x);
        }
        reveal(unprotect_fn);
        lemma_kbit_nonzero(0u8, j);
    }
}

/// The end of `t`'s protector unprotects it, and the slots that hold it (`ends`).
#[verifier::spinoff_prover]
pub proof fn lemma_xprel_unprotect(a: AbsState, d: XDrv, pend: u8, t: nat, ends: u8)
    requires
        xstr(a, d),
        xprel(a, d, pend),
        t < a.count,
        forall|j: int|
            0 <= j < 6 ==> ((ends & #[trigger] kbit(j)) != 0u8) == (kslot(d.s, j).chosen && d.hold[j]
                == t),
    ensures
        xprel(set_node(a, t, unprotect(a.nodes[t])), XDrv { s: kunprotect(d.s, ends), ..d },
            pend & !ends),
{
    hide(xperm_j);
    let b = set_node(a, t, unprotect(a.nodes[t]));
    let d2 = XDrv { s: kunprotect(d.s, ends), ..d };
    lemma_xprel_get(a, d, pend);
    lemma_of_unprotect(a.nodes[t]);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xperm_j(b, d2, pend & !ends, j) by {
        assert(xperm_j(a, d, pend, j));
        lemma_xprel_unprotect_j(a, d, pend, t, ends, j);
    }
    lemma_kunprotect_j(d.s, ends, 0);
    assert(xw0(b, d2)) by {
        if !d2.s.any_write {
            assert forall|q: nat| #[trigger] mtag(b, q) && b.nodes[q].perm == Perm::Active implies q
                == 0 by {
                assert(mtag(a, q));
            }
        }
    }
    assert(pend & !ends < 64) by {
        assert(pend & !ends <= pend) by (bit_vector);
    }
    reveal(xprel);
}

/// The unprotect of a protector end keeps every exact slot exact.
#[verifier::spinoff_prover]
pub proof fn lemma_xexact_unprotect(a: AbsState, d: XDrv, pend: u8, t: nat, ends: u8)
    requires
        xstr(a, d),
        xprel(a, d, pend),
        t < a.count,
        forall|j: int|
            0 <= j < 6 ==> ((ends & #[trigger] kbit(j)) != 0u8) == (kslot(d.s, j).chosen && d.hold[j]
                == t),
    ensures
        forall|j: int|
            0 <= j < 6 && #[trigger] xexact(a, d, j) ==> xexact(set_node(a, t, unprotect(
                a.nodes[t])), XDrv { s: kunprotect(d.s, ends), ..d }, j),
{
    hide(unprotect_fn);
    let b = set_node(a, t, unprotect(a.nodes[t]));
    let d2 = XDrv { s: kunprotect(d.s, ends), ..d };
    lemma_xprel_get(a, d, pend);
    lemma_xstr_get(a, d);
    lemma_of_unprotect(a.nodes[t]);
    assert forall|j: int| 0 <= j < 6 && #[trigger] xexact(a, d, j) implies xexact(b, d2, j) by {
        lemma_kunprotect_j(d.s, ends, j);
        let x = kslot(d.s, j);
        if x.chosen {
            assert(xslot_ok(a, d, j));
            assert(xperm_j(a, d, pend, j));
            assert(slot_ok(x));
            let h = d.hold[j];
            lemma_slot_unprotect(x);
            if ends & kbit(j) != 0u8 {
                assert(h == t);
                assert(of_node(b.nodes[h]) == w_unprotect(of_node(a.nodes[h])));
            } else {
                assert(b.nodes[h] == a.nodes[h]);
            }
        } else {
            reveal(unprotect_fn);
        }
    }
}

/// One slot of the skipped-end bookkeeping when the tree's end changes nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_xprel_skip_nochange_j(a: AbsState, d: XDrv, pend: u8, c: u8, j: int)
    requires
        xrel(a, d),
        xperm_j(a, d, pend, j),
        0 <= j < 6,
    ensures
        xperm_j(a, XDrv { s: kend_skip(d.s, c), ..d }, pend, j),
{
    hide(xsr);
    hide(kend_skip);
    hide(kend_plan);
    let pl = kend_plan(d.s, c);
    lemma_kend_skip_j(d.s, c, j);
    let x = kslot(d.s, j);
    lemma_xstr_ti(a, d);
    if x.chosen && d.s.cell & kbit(j) != 0u8 {
    } else if x.chosen {
        lemma_xstr_get(a, d);
        assert(xslot_ok(a, d, j));
        let h = d.hold[j];
        let n = of_node(a.nodes[h]);
        lemma_ti_node(a, h);
        lemma_kwild_slots_j(a, d, j);
        assert(pl.wild_slots == kwild_slots(d.s)) by {
            reveal(kend_plan);
        }
        lemma_xsr_skip(x, n, n, x.tree == 0, pend & kbit(j) != 0u8, pl.skipped, pl.below & kbit(j)
            != 0u8, pl.wild_slots & kbit(j) != 0u8, false);
    }
}

/// The skipped-end bookkeeping when the tree's end changes nothing: `maybe_disabled` may be set
/// more, which the relation allows.
pub proof fn lemma_xprel_skip_nochange(a: AbsState, d: XDrv, pend: u8, c: u8)
    requires
        xrel(a, d),
        xprel(a, d, pend),
    ensures
        xprel(a, XDrv { s: kend_skip(d.s, c), ..d }, pend),
{
    hide(xperm_j);
    hide(kend_skip);
    let d1 = XDrv { s: kend_skip(d.s, c), ..d };
    lemma_xprel_get(a, d, pend);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xperm_j(a, d1, pend, j) by {
        lemma_xprel_skip_nochange_j(a, d, pend, c, j);
    }
    lemma_kend_skip_j(d.s, c, 0);
    reveal(xprel);
}

// ---------------------------------------------------------------------------------------------
// The protector end of `W` or `T`: the skipped wildcard trees
// ---------------------------------------------------------------------------------------------

pub proof fn lemma_kskipped_j(s: KState, mine: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        (kskipped(s, mine) & kbit(j) != 0u8) == (kslot(s, j).chosen && kslot(s, j).tree != 0
            && s.tree_older[(kslot(s, j).tree % 14) as int] & mine != 0u8),
{
    let c0 = s.w.chosen && s.w.tree != 0 && s.tree_older[(s.w.tree % 14) as int] & mine != 0;
    let c1 = s.t.chosen && s.t.tree != 0 && s.tree_older[(s.t.tree % 14) as int] & mine != 0;
    let c2 = s.e1.chosen && s.e1.tree != 0 && s.tree_older[(s.e1.tree % 14) as int] & mine != 0;
    let c3 = s.e2.chosen && s.e2.tree != 0 && s.tree_older[(s.e2.tree % 14) as int] & mine != 0;
    let c4 = s.e3.chosen && s.e3.tree != 0 && s.tree_older[(s.e3.tree % 14) as int] & mine != 0;
    let c5 = s.e4.chosen && s.e4.tree != 0 && s.tree_older[(s.e4.tree % 14) as int] & mine != 0;
    lemma_m6_kbit(c0, c1, c2, c3, c4, c5, j);
}

pub proof fn lemma_kholders_j(s: KState, b: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        (kholders(s, b) & kbit(j) != 0u8) == (kslot(s, j).chosen && kslot(s, j).anc & b != 0u8),
        kholders(s, b) < 64,
{
    lemma_m6_kbit(s.w.chosen && s.w.anc & b != 0, s.t.chosen && s.t.anc & b != 0, s.e1.chosen
        && s.e1.anc & b != 0, s.e2.chosen && s.e2.anc & b != 0, s.e3.chosen && s.e3.anc & b != 0,
        s.e4.chosen && s.e4.anc & b != 0, j);
    lemma_m6_bit6(s.w.chosen && s.w.anc & b != 0, s.t.chosen && s.t.anc & b != 0, s.e1.chosen
        && s.e1.anc & b != 0, s.e2.chosen && s.e2.anc & b != 0, s.e3.chosen && s.e3.anc & b != 0,
        s.e4.chosen && s.e4.anc & b != 0);
}

/// `mine` of `kend_acc` for the end of slot `i`'s tag `t`: the slots of `t`'s subtree that are
/// exposed or record an exposed `Cell` (`cexposed`).
pub open spec fn xmine(s: KState, i: int) -> u8 {
    ((kholders(s, kbit(i)) & !kbit(i)) | kbit(i)) & (kexposed(s) | s.cexposed)
}

pub proof fn lemma_xmine_j(a: AbsState, d: XDrv, i: int, j: int)
    requires
        xrel(a, d),
        0 <= i < 6,
        0 <= j < 6,
        kslot(d.s, i).chosen,
    ensures
        (xmine(d.s, i) & kbit(j) != 0u8) == (kslot(d.s, j).chosen && (kslot(d.s, j).exposed || (
        d.s.cexposed & kbit(j)) != 0u8) && a.nodes[d.hold[j]].ancestors.contains(d.hold[i])),
        (kholders(d.s, kbit(i)) & !kbit(i)) & kbit(j) != 0u8 ==> kslot(d.s, j).chosen && j != i,
{
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    let b = kbit(i);
    let ho = kholders(d.s, b);
    lemma_kholders_j(d.s, b, j);
    lemma_kmasks_j(d.s, j);
    lemma_kmasks_j(d.s, i);
    let e = kexposed(d.s);
    let cx = d.s.cexposed;
    let bj = kbit(j);
    assert((((ho & !b) | b) & (e | cx) & bj != 0u8) == ((ho & bj != 0u8 && b & bj == 0u8 || b & bj
        != 0u8) && (e & bj != 0u8 || cx & bj != 0u8))) by (bit_vector)
        requires
            bj == 1u8 || bj == 2u8 || bj == 4u8 || bj == 8u8 || bj == 16u8 || bj == 32u8,
    ;
    assert(((ho & !b) & bj != 0u8) == (ho & bj != 0u8 && b & bj == 0u8)) by (bit_vector)
        requires
            bj == 1u8 || bj == 2u8 || bj == 4u8 || bj == 8u8 || bj == 16u8 || bj == 32u8,
    ;
    lemma_kbit_pair(i, j);
    assert(xslot_ok(a, d, i));
    assert(xslot_exp(a, d, j));
    if kslot(d.s, j).chosen {
        assert(xanc_ok(a, d, j, i));
        assert(xslot_ok(a, d, j));
    }
    if j == i {
        reveal(ti);
    }
}

/// Two slot bits meet exactly when the slots are the same.
pub proof fn lemma_kbit_pair(i: int, j: int)
    requires
        0 <= i < 6,
        0 <= j < 6,
    ensures
        (kbit(i) & kbit(j) != 0u8) == (i == j),
{
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
    assert(1u8 & 2u8 == 0u8 && 1u8 & 4u8 == 0u8 && 1u8 & 8u8 == 0u8 && 1u8 & 16u8 == 0u8 && 1u8 & 32u8
        == 0u8 && 2u8 & 4u8 == 0u8 && 2u8 & 8u8 == 0u8 && 2u8 & 16u8 == 0u8 && 2u8 & 32u8 == 0u8 && 4u8
        & 8u8 == 0u8 && 4u8 & 16u8 == 0u8 && 4u8 & 32u8 == 0u8 && 8u8 & 16u8 == 0u8 && 8u8 & 32u8
        == 0u8 && 16u8 & 32u8 == 0u8) by (bit_vector);
    assert(2u8 & 1u8 == 0u8 && 4u8 & 1u8 == 0u8 && 8u8 & 1u8 == 0u8 && 16u8 & 1u8 == 0u8 && 32u8 & 1u8
        == 0u8 && 4u8 & 2u8 == 0u8 && 8u8 & 2u8 == 0u8 && 16u8 & 2u8 == 0u8 && 32u8 & 2u8 == 0u8 && 8u8
        & 4u8 == 0u8 && 16u8 & 4u8 == 0u8 && 32u8 & 4u8 == 0u8 && 16u8 & 8u8 == 0u8 && 32u8 & 8u8
        == 0u8 && 32u8 & 16u8 == 0u8) by (bit_vector);
    assert(1u8 & 1u8 != 0u8 && 2u8 & 2u8 != 0u8 && 4u8 & 4u8 != 0u8 && 8u8 & 8u8 != 0u8 && 16u8 & 16u8
        != 0u8 && 32u8 & 32u8 != 0u8) by (bit_vector);
}

/// A slot of `mine` stands for an exposed tag of `t`'s subtree: its own, or a `Cell` it records.
pub proof fn lemma_mine_exposed(a: AbsState, d: XDrv, i: int, m: int) -> (v: nat)
    requires
        xrel(a, d),
        0 <= i < 6,
        0 <= m < 6,
        kslot(d.s, i).chosen,
        xmine(d.s, i) & kbit(m) != 0u8,
    ensures
        exposed_mine(a, d.hold[i], v),
        xstands(a, d, v, m),
        kslot(d.s, m).chosen,
{
    lemma_xmine_j(a, d, i, m);
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    assert(xslot_ok(a, d, m));
    assert(xslot_exp(a, d, m));
    assert(xslot_ok(a, d, i));
    let t = d.hold[i];
    let h = d.hold[m];
    if kslot(d.s, m).exposed {
        if h != t {
            assert(desc_of(a, t, h));
        }
        h
    } else {
        let v = choose|v: nat| xcrep(a, d, v, m);
        assert(xstands(a, d, v, m));
        lemma_ti_pair(a, v, h);
        assert(a.nodes[v].ancestors.contains(t));
        if v != t {
            assert(desc_of(a, t, v));
        }
        v
    }
}

/// An exposed tag of `t`'s subtree is a slot of `mine` (`t` in the allocation's tree, no
/// `many_exposed`).
pub proof fn lemma_exposed_mine_slot(a: AbsState, d: XDrv, i: int, v: nat) -> (m: int)
    requires
        xrel(a, d),
        0 <= i < 6,
        kslot(d.s, i).chosen,
        kslot(d.s, i).tree == 0,
        !d.s.many_exposed,
        exposed_mine(a, d.hold[i], v),
    ensures
        0 <= m < 6,
        xmine(d.s, i) & kbit(m) != 0u8,
        xstands(a, d, v, m),
{
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    let t = d.hold[i];
    assert(xslot_ok(a, d, i));
    assert(v < a.count);
    assert(a.nodes[v].ancestors.contains(t)) by {
        if v == t {
            reveal(ti);
        }
    }
    lemma_ti_pair(a, v, t);
    assert(a.nodes[v].main);
    assert(v != 0) by {
        if v == 0 {
            lemma_ti_pair(a, 0nat, t);
        }
    }
    if xany(d, v) {
        let m = lemma_xset_get(d, v);
        lemma_xmine_j(a, d, i, m);
        assert(xslot_exp(a, d, m));
        assert(xstands(a, d, v, m));
        m
    } else if xcexp(a, d, v) {
        // A `Cell` recorded in slot `m`, which is in `t`'s subtree.
        let m = choose|m: int|
            0 <= m < 6 && kslot(d.s, m).chosen && (d.s.cexposed & kbit(m)) != 0u8 && #[trigger] xcrep(
                a, d, v, m);
        assert(xcrep(a, d, v, m));
        assert(a.nodes[d.hold[m]].ancestors.contains(t));
        lemma_xmine_j(a, d, i, m);
        assert(xstands(a, d, v, m));
        m
    } else {
        // Not a `Cell` recorded as the root: `t` is above it.
        assert(!xcroot(a, d, v));
        assert(false);
        0
    }
}

/// The smallest exposed tag of `t`'s subtree.
pub proof fn lemma_min_exposed(a: AbsState, t: nat, v: nat)
    requires
        exposed_mine(a, t, v),
    ensures
        exposed_mine(a, t, min_exposed(a, t)),
        min_exposed(a, t) <= v,
        forall|u: nat| #[trigger] exposed_mine(a, t, u) ==> min_exposed(a, t) <= u,
{
    let st = ISet::new(|u: nat| exposed_mine(a, t, u));
    assert(st.contains(v));
    lemma_min_exists(st, v);
    let m = choose|m: nat| st.contains(m) && forall|u: nat| #[trigger] st.contains(u) ==> m <= u;
    assert(exposed_mine(a, t, m) && forall|u: nat| #[trigger] exposed_mine(a, t, u) ==> m <= u) by {
        assert forall|u: nat| #[trigger] exposed_mine(a, t, u) implies m <= u by {
            assert(st.contains(u));
        }
    }
}

/// A slot of a wildcard tree is skipped by the end of `W`'s or `T`'s tag exactly when the code
/// skips it: some exposed slot of the tag's subtree is older than the slot's tree.
#[verifier::spinoff_prover]
pub proof fn lemma_end_skipped_slot(a: AbsState, d: XDrv, i: int, j: int)
    requires
        xrel(a, d),
        0 <= i < 6,
        0 <= j < 6,
        kslot(d.s, i).chosen,
        kslot(d.s, i).tree == 0,
        kslot(d.s, j).chosen,
        kslot(d.s, j).tree != 0,
        !d.s.many_exposed,
    ensures
        end_skipped(a, d.hold[i], d.hold[j]) == (d.s.tree_older[kslot(d.s, j).tree as int]
            & xmine(d.s, i) != 0u8),
{
    lemma_xstr_get(a, d);
    let t = d.hold[i];
    let h = d.hold[j];
    let tau = kslot(d.s, j).tree;
    let r = d.roots[tau as int];
    let mine = xmine(d.s, i);
    let o = d.s.tree_older[tau as int];
    assert(xslot_ok(a, d, j));
    assert(xroot_ok(a, d, tau as int));
    lemma_lowest_root(a, d, h, tau);
    lemma_lowest(a, h);
    if o & mine != 0u8 {
        assert(o & mine < 64) by {
            lemma_xmine_lt(d.s, i);
            lemma_and_lt2(o, mine);
        }
        let m = lemma_kbit_some(o & mine);
        lemma_andnot_bits6(o, mine, m);
        let v = lemma_mine_exposed(a, d, i, m);
        assert(xolder_ok(a, d, tau as int, m));
        assert(d.hold[m] < r);
        assert(v < r) by {
            if v != d.hold[m] {
                assert(xcrep(a, d, v, m));
            }
        }
        lemma_min_exposed(a, t, v);
        assert forall|u: nat| #[trigger] a.nodes[h].ancestors.contains(u) implies u > min_exposed(a,
            t) by {}
        assert(end_skipped(a, t, h));
    }
    if end_skipped(a, t, h) {
        let v = choose|v: nat| #[trigger] exposed_mine(a, t, v);
        lemma_min_exposed(a, t, v);
        let m0 = min_exposed(a, t);
        let m = lemma_exposed_mine_slot(a, d, i, m0);
        lemma_xmine_j(a, d, i, m);
        assert(kslot(d.s, m).chosen);
        assert(a.nodes[h].ancestors.contains(r));
        assert(r > m0);
        assert(d.hold[m] < r) by {
            if m0 != d.hold[m] {
                assert(xcrep(a, d, m0, m));
            }
        }
        assert(xolder_ok(a, d, tau as int, m));
        assert(o & kbit(m) != 0u8);
        lemma_andnot_bits6(o, mine, m);
        assert((o & mine) & kbit(m) != 0u8);
        lemma_kbit_nonzero(o & mine, m);
        assert(o & mine != 0u8);
    } else {
        if o & mine != 0u8 {
            assert(end_skipped(a, t, h));
        }
    }
}

pub proof fn lemma_xmine_lt(s: KState, i: int)
    requires
        0 <= i < 6,
    ensures
        xmine(s, i) < 64,
{
    lemma_kholders_j(s, kbit(i), 0);
    lemma_kbit_nonzero(0u8, i);
    let e = kexposed(s) | s.cexposed;
    let ho = kholders(s, kbit(i));
    let b = kbit(i);
    assert(((ho & !b) | b) & e < 64) by (bit_vector)
        requires
            ho < 64,
            b < 64,
    ;
}

// ---------------------------------------------------------------------------------------------
// The protector end of `W` or `T`
// ---------------------------------------------------------------------------------------------

/// The plan of the end of an own-reference tag whose slot is `i`.
pub proof fn lemma_kend_plan_own(s: KState, c: u8, i: int)
    requires
        0x40u8 <= c < 0x80u8,
        0 <= i < 6,
        kslot_of(s, kbelow(c)) == kbit(i),
        kbelow(c) != 0u8,
    ensures
        ({
            let p = kend_plan(s, c);
            &&& p.ends == kbit(i)
            &&& p.below == kbelow(c)
            &&& p.kind == 1
            &&& p.is_w == (i == 0)
            &&& p.is_t == (i == 1)
            &&& p.skipped == (i >= 2 && s.cell & kbit(i) == 0u8)
            &&& p.wild_slots == kwild_slots(s)
        }),
{
    hide(kslot_of);
    let cc = s.cell;
    let bi = kbit(i);
    assert((bi & !3u8 & !cc != 0u8) == (bi & !3u8 != 0u8 && cc & bi == 0u8)) by (bit_vector)
        requires
            bi == 1u8 || bi == 2u8 || bi == 4u8 || bi == 8u8 || bi == 16u8 || bi == 32u8,
    ;
    assert(c >> 6u8 == 1u8) by (bit_vector)
        requires
            0x40u8 <= c && c < 0x80u8,
    ;
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
    assert(1u8 & 1u8 != 0u8 && 2u8 & 1u8 == 0u8 && 4u8 & 1u8 == 0u8 && 8u8 & 1u8 == 0u8 && 16u8 & 1u8
        == 0u8 && 32u8 & 1u8 == 0u8) by (bit_vector);
    assert(1u8 & 2u8 == 0u8 && 2u8 & 2u8 != 0u8 && 4u8 & 2u8 == 0u8 && 8u8 & 2u8 == 0u8 && 16u8 & 2u8
        == 0u8 && 32u8 & 2u8 == 0u8) by (bit_vector);
    assert(1u8 & !3u8 == 0u8 && 2u8 & !3u8 == 0u8 && 4u8 & !3u8 != 0u8 && 8u8 & !3u8 != 0u8 && 16u8
        & !3u8 != 0u8 && 32u8 & !3u8 != 0u8) by (bit_vector);
}

/// The slot that holds tag `t`, from its own-reference tag: `kend_plan`'s `ends`.
#[verifier::spinoff_prover]
pub proof fn lemma_kend_own(a: AbsState, d: XDrv, t: nat) -> (i: int)
    requires
        xrel(a, d),
        t < a.count,
        0x40u8 <= d.tags[t as int] < 0x80u8,
    ensures
        0 <= i < 6,
        kslot(d.s, i).chosen,
        d.hold[i] == t,
        kslot(d.s, i).anc == kbelow(d.tags[t as int]),
        kslot_of(d.s, kbelow(d.tags[t as int])) == kbit(i),
        kbelow(d.tags[t as int]) != 0u8,
        forall|j: int|
            0 <= j < 6 ==> ((kbit(i) & #[trigger] kbit(j)) != 0u8) == (kslot(d.s, j).chosen
                && d.hold[j] == t),
{
    let c = d.tags[t as int];
    lemma_xstr_get(a, d);
    assert(xtag_ok(a, d, t));
    let i = lemma_xslot_of_tag(a, d, t);
    let b = kbelow(c);
    assert(xanc_ok(a, d, i, i));
    assert(xslot_ok(a, d, i));
    reveal(ti);
    assert(a.nodes[t].ancestors.contains(t));
    lemma_kbit_nonzero(b, i);
    assert forall|j: int| 0 <= j < 6 implies ((kbit(i) & #[trigger] kbit(j)) != 0u8) == (kslot(d.s,
        j).chosen && d.hold[j] == t) by {
        lemma_kbit_pair(i, j);
        if kslot(d.s, j).chosen && d.hold[j] == t {
            assert(xheld(d, j, t));
        }
    }
    let so = kslot_of(d.s, b);
    assert forall|j: int| 0 <= j < 6 implies ((so & #[trigger] kbit(j)) != 0u8) == ((kbit(i) & kbit(
        j)) != 0u8) by {
        lemma_m6_kbit(d.s.w.chosen && d.s.w.anc == b, d.s.t.chosen && d.s.t.anc == b,
            d.s.e1.chosen && d.s.e1.anc == b, d.s.e2.chosen && d.s.e2.anc == b, d.s.e3.chosen
            && d.s.e3.anc == b, d.s.e4.chosen && d.s.e4.anc == b, j);
        lemma_kbit_pair(i, j);
        if kslot(d.s, j).chosen && kslot(d.s, j).anc == b {
            assert(d.hold[j] == t);
            assert(xheld(d, j, t));
        }
    }
    lemma_m6_bit6(d.s.w.chosen && d.s.w.anc == b, d.s.t.chosen && d.s.t.anc == b, d.s.e1.chosen
        && d.s.e1.anc == b, d.s.e2.chosen && d.s.e2.anc == b, d.s.e3.chosen && d.s.e3.anc == b,
        d.s.e4.chosen && d.s.e4.anc == b);
    lemma_kbit_nonzero(0u8, i);
    assert(kbit(i) < 64) by {
        lemma_kbit_nonzero(0u8, i);
    }
    assert forall|j: int| 0 <= j < 6 implies ((so & #[trigger] kbit(j)) != 0u8) == ((kbit(i)
        & kbit(j)) != 0u8) by {
        lemma_m6_kbit(d.s.w.chosen && d.s.w.anc == b, d.s.t.chosen && d.s.t.anc == b,
            d.s.e1.chosen && d.s.e1.anc == b, d.s.e2.chosen && d.s.e2.anc == b, d.s.e3.chosen
            && d.s.e3.anc == b, d.s.e4.chosen && d.s.e4.anc == b, j);
        lemma_kbit_pair(i, j);
        if kslot(d.s, j).chosen && kslot(d.s, j).anc == b {
            assert(xheld(d, j, t));
        }
    }
    lemma_kbits_eq(so, kbit(i));
    i
}

/// The end access of `W`'s or `T`'s tag `t` (slot `i`): its masks agree with the tree's sets.
#[verifier::spinoff_prover]
pub proof fn lemma_xmasks_end_wt(a: AbsState, d: XDrv, t: nat, i: int, j: int)
    requires
        xrel(a, d),
        t < a.count,
        0 <= i < 2,
        0 <= j < 6,
        kslot(d.s, i).chosen,
        kslot(d.s, i).tree == 0,
        d.hold[i] == t,
        !d.s.many_exposed || kwild_slots(d.s) == 0u8,
    ensures
        ({
            let s = d.s;
            let anc = kslot(s, i).anc;
            let bit = kbit(i);
            let desc = kholders(s, bit) & !bit;
            let mine = xmine(s, i);
            let skip = if kwild_slots(s) != 0u8 && mine != 0u8 { kskipped(s, mine) } else { 0u8 };
            let fm = kchosen(s) & !anc & !desc & !skip;
            xmasks_j(a, d, local_set(a, t), end_foreign(a, t), anc, fm, 0u8, j)
        }),
{
    let s = d.s;
    let anc = kslot(s, i).anc;
    let bit = kbit(i);
    let desc = kholders(s, bit) & !bit;
    let mine = xmine(s, i);
    let skip = if kwild_slots(s) != 0u8 && mine != 0u8 { kskipped(s, mine) } else { 0u8 };
    let fm = kchosen(s) & !anc & !desc & !skip;
    lemma_xstr_get(a, d);
    lemma_kbit_nonzero(0u8, j);
    reveal(end_foreign);
    if kslot(s, j).chosen {
        let h = d.hold[j];
        assert(xslot_ok(a, d, j));
        assert(xslot_ok(a, d, i));
        assert(xanc_ok(a, d, i, j));
        assert(xinj(d, i, j));
        lemma_xmine_j(a, d, i, j);
        lemma_kholders_j(s, bit, j);
        lemma_kbit_pair(i, j);
        lemma_kmasks_j(s, j);
        lemma_kskipped_j(s, mine, j);
        lemma_kwild_slots_j(a, d, j);
        let b = kbit(j);
        let ch = kchosen(s);
        assert(((ch & !anc & !desc & !skip) & b != 0u8) == (ch & b != 0u8 && anc & b == 0u8 && desc
            & b == 0u8 && skip & b == 0u8)) by (bit_vector)
            requires
                b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
        ;
        let hb = kholders(s, bit);
        assert(((hb & !bit) & b != 0u8) == (hb & b != 0u8 && bit & b == 0u8)) by (bit_vector)
            requires
                b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
        ;
        assert(xanc_ok(a, d, j, i));
        // Descendants.
        assert((desc & b != 0u8) == desc_of(a, t, h));
        // Skipped wildcard trees.
        if kslot(s, j).tree != 0 {
            assert(kslot(s, j).tree <= 13);
            assert((kslot(s, j).tree % 14) as int == kslot(s, j).tree as int);
            lemma_end_skipped_slot(a, d, i, j);
            if mine == 0u8 {
                let o = s.tree_older[kslot(s, j).tree as int];
                assert(o & 0u8 == 0u8) by (bit_vector);
            }
            assert((skip & b != 0u8) == end_skipped(a, t, h));
        } else {
            assert(a.nodes[h].main);
            assert(!end_skipped(a, t, h));
            assert(skip & b == 0u8);
        }
        // Local tags are the ancestors of `t`, of the allocation's tree.
        if anc & b != 0u8 {
            assert(a.nodes[t].ancestors.contains(h));
            lemma_ti_pair(a, t, h);
            assert(a.nodes[h].main);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Exact slots (for the completeness half)
// ---------------------------------------------------------------------------------------------

/// Slot `j`'s node is its tag's, exactly.
pub open spec fn xexact(a: AbsState, d: XDrv, j: int) -> bool {
    kslot(d.s, j).chosen ==> slot_node(kslot(d.s, j)) == of_node(a.nodes[d.hold[j]])
}

/// An access the tree accepts keeps an exact slot exact.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xexact_apply_j(a: AbsState, d: XDrv, pend: u8, l: ISet<nat>, f: ISet<nat>,
    wr: bool, lm: u8, fm: u8, local0: u8, wrote: bool, j: int)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        0 <= j < 6,
        tapply(a, l, f, wr) is Some,
        xmasks_j(a, d, l, f, lm, fm, local0, j),
        kapply(d.s, lm, fm, wr).0 == WATCHED_OK,
        xexact(a, d, j),
    ensures
        xexact(tapply(a, l, f, wr)->Some_0, XDrv { s: xacc(d, lm, fm, wr, local0, wrote), ..d },
            j),
{
    hide(kapply);
    hide(kkeep);
    hide(kwrote);
    hide(kkept);
    hide(step_fn);
    hide(check_fn);
    let x = kslot(d.s, j);
    lemma_xacc_j(d, lm, fm, wr, local0, wrote, j);
    let nc0 = d.s.cell & kbit(j) == 0u8;
    lemma_slot_keep(x, x.chosen && lm & kbit(j) != 0u8 && nc0, x.chosen && fm & kbit(j) != 0u8
        && nc0, wr);
    if x.chosen {
        lemma_xprel_get(a, d, pend);
        assert(xperm_j(a, d, pend, j));
        lemma_xstr_get(a, d);
        assert(xslot_ok(a, d, j));
        let h = d.hold[j];
        // An exact slot holds no `Cell`.
        assert(d.s.cell & kbit(j) == 0u8);
        lemma_slot_keep(x, x.chosen && lm & kbit(j) != 0u8, x.chosen && fm & kbit(j) != 0u8, wr);
        lemma_xtree_step(a, l, f, wr, h);
        let lj = lm & kbit(j) != 0u8;
        let fj = fm & kbit(j) != 0u8;
        assert(slot_ok(x));
        lemma_slot_check(x, lj, fj, wr);
        lemma_slot_step(x, lj, fj, wr);
        let kj = !wr && x.maybe_disabled && (x.active || x.protected) && local0 & kbit(j) != 0u8;
        let y = step_fn(x, lj, fj, wr);
        let nc = d.s.cell & kbit(j) == 0u8;
        assert((x.chosen && lj && nc) == lj && (x.chosen && fj && nc) == fj);
        assert(kslot(xacc(d, lm, fm, wr, local0, wrote), j) == kwrote_slot(kkeep_slot(y, kj),
            wrote));
        assert(slot_node(kwrote_slot(kkeep_slot(y, kj), wrote)) == slot_node(y));
        assert(xmasks_j(a, d, l, f, lm, fm, local0, j));
        assert(kind_of(lj, fj) == kof(l, f, h));
    }
}

/// An access the tree accepts keeps every exact slot exact.
pub proof fn lemma_xexact_apply(a: AbsState, d: XDrv, pend: u8, l: ISet<nat>, f: ISet<nat>,
    wr: bool, lm: u8, fm: u8, local0: u8, wrote: bool)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        tapply(a, l, f, wr) is Some,
        forall|j: int| 0 <= j < 6 ==> #[trigger] xmasks_j(a, d, l, f, lm, fm, local0, j),
        kapply(d.s, lm, fm, wr).0 == WATCHED_OK,
    ensures
        forall|j: int|
            0 <= j < 6 && #[trigger] xexact(a, d, j) ==> xexact(tapply(a, l, f, wr)->Some_0,
                XDrv { s: xacc(d, lm, fm, wr, local0, wrote), ..d }, j),
{
    assert forall|j: int| 0 <= j < 6 && #[trigger] xexact(a, d, j) implies xexact(tapply(a, l,
        f, wr)->Some_0, XDrv { s: xacc(d, lm, fm, wr, local0, wrote), ..d }, j) by {
        lemma_xexact_apply_j(a, d, pend, l, f, wr, lm, fm, local0, wrote, j);
    }
}

/// The codes with which the code gives up (fails closed) instead of reporting undefined
/// behavior.
pub open spec fn kgiveup(c: u8) -> bool {
    c == WATCHED_UNKNOWN || c == WATCHED_UNKNOWN_EXPOSED || c == WATCHED_UNKNOWN_WILDCARD || c
        == WATCHED_UNKNOWN_MANY_EXPOSED
}

// ---------------------------------------------------------------------------------------------
// The protector end event
// ---------------------------------------------------------------------------------------------

/// An access that reaches no slot changes nothing.
pub proof fn lemma_kapply_zero(s: KState)
    ensures
        kapply(s, 0u8, 0u8, false) == (WATCHED_OK, s),
{
    hide(step_fn);
    hide(check_fn);
    let c = s.cell;
    assert(0u8 & !c == 0u8) by (bit_vector);
    assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8 && 0u8 & 4u8 == 0u8 && 0u8 & 8u8 == 0u8 && 0u8
        & 16u8 == 0u8 && 0u8 & 32u8 == 0u8) by (bit_vector);
    lemma_slot_none(s.w, false);
    lemma_slot_none(s.t, false);
    lemma_slot_none(s.e1, false);
    lemma_slot_none(s.e2, false);
    lemma_slot_none(s.e3, false);
    lemma_slot_none(s.e4, false);
}

pub proof fn lemma_kskip_slot_none(x: WatchedSlot, above: bool, wild: bool)
    ensures
        kskip_slot(x, false, above, wild) == x,
{
}

/// An end that is not skipped does no bookkeeping.
pub proof fn lemma_kend_skip_same(s: KState, c: u8)
    requires
        !kend_plan(s, c).skipped,
    ensures
        kend_skip(s, c) == s,
{
    hide(kskip_slot);
    hide(kend_plan);
    let p = kend_plan(s, c);
    lemma_kskip_slot_none(s.w, p.below & 1 != 0, p.wild_slots & 1 != 0);
    lemma_kskip_slot_none(s.t, p.below & 2 != 0, p.wild_slots & 2 != 0);
    lemma_kskip_slot_none(s.e1, p.below & 4 != 0, p.wild_slots & 4 != 0);
    lemma_kskip_slot_none(s.e2, p.below & 8 != 0, p.wild_slots & 8 != 0);
    lemma_kskip_slot_none(s.e3, p.below & 16 != 0, p.wild_slots & 16 != 0);
    lemma_kskip_slot_none(s.e4, p.below & 32 != 0, p.wild_slots & 32 != 0);
}

/// The code's verdict at a protector end when it gives up.
pub proof fn lemma_kend_code(s: KState, tag: u8)
    requires
        !s.lost,
    ensures
        ({
            let p = kend_plan(s, tag);
            let s1 = kend_skip(s, tag);
            let a = kend_acc(s, s1, tag);
            let orphan = p.below != 0 && p.kind == 1 && p.ends == 0;
            &&& orphan ==> kend(s, tag).0 == WATCHED_UNKNOWN
            &&& !orphan && a.in_wild_tree ==> kend(s, tag).0 == WATCHED_UNKNOWN_WILDCARD
            &&& !orphan && !a.in_wild_tree && a.many ==> kend(s, tag).0
                == WATCHED_UNKNOWN_MANY_EXPOSED
        }),
{
    hide(kend_skip);
    hide(kend_plan);
    hide(kend_acc);
    hide(kapply);
    hide(kunprotect);
}

/// The tree's end access, before the unprotect.
pub proof fn lemma_end_mid(a: AbsState, q: nat)
    requires
        ti(a),
        root_ok(a),
        q < a.count,
        a.nodes[q].main,
        tapply(a, local_set(a, q), end_foreign(a, q), a.nodes[q].perm == Perm::Active) is Some,
    ensures
        ({
            let b = tapply(a, local_set(a, q), end_foreign(a, q), a.nodes[q].perm
                == Perm::Active)->Some_0;
            &&& tshape(a, b)
            &&& ti(b)
            &&& root_ok(b)
            &&& q < b.count
        }),
{
    let l = local_set(a, q);
    let f = end_foreign(a, q);
    let k = a.nodes[q].perm == Perm::Active;
    lemma_tapply(a, l, f, k);
    let b = tapply(a, l, f, k)->Some_0;
    assert forall|t: nat| t < a.count implies #[trigger] same_shape(b.nodes[t], a.nodes[t])
        && b.nodes[t].exposed == a.nodes[t].exposed by {
        assert(same_place(b.nodes[t], a.nodes[t]));
    }
    lemma_end_closure(a, q);
    lemma_tapply_ti(a, l, f, k);
    assert(a.nodes[q].ancestors.contains(0nat));
    assert(l.contains(0nat));
    lemma_root_apply(a, l, f, k);
}

/// What the end of a slot's protector reads from the slot is its tag's.
pub proof fn lemma_xsr_end(x: WatchedSlot, n: Node, main: bool, pend: bool)
    requires
        xsr(x, of_node(n), main, pend),
    ensures
        (x.protected && x.initialized && x.valid) == end_cond(n),
        x.protected && x.initialized && x.valid ==> (x.active && !x.frozen) == (n.perm
            == Perm::Active),
{
}

/// The end of the protector of `W`'s or `T`'s tag `t` (slot `i`), when the tree and the code
/// accept it: the code applies the tree's end access to every slot, then unprotects slot `i`.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub proof fn lemma_xprel_end_wt(a: AbsState, d: XDrv, pend: u8, t: nat, i: int) -> (pend2: u8)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        t < a.count,
        t < d.tags.len(),
        0x40u8 <= d.tags[t as int] < 0x80u8,
        0 <= i < 2,
        kslot(d.s, i).chosen,
        d.hold[i] == t,
        kslot(d.s, i).anc == kbelow(d.tags[t as int]),
        kslot_of(d.s, kbelow(d.tags[t as int])) == kbit(i),
        kbelow(d.tags[t as int]) != 0u8,
        forall|j: int|
            0 <= j < 6 ==> ((kbit(i) & #[trigger] kbit(j)) != 0u8) == (kslot(d.s, j).chosen
                && d.hold[j] == t),
        tree_end(a, t) is Ok,
        !kgiveup(kend(d.s, d.tags[t as int]).0),
    ensures
        kend(d.s, d.tags[t as int]).0 == WATCHED_OK,
        xprel(tree_end(a, t)->Ok_0, XDrv { s: kend(d.s, d.tags[t as int]).1, ..d }, pend2),
        pend2 & !pend == 0u8,
{
    hide(kend);
    lemma_klost(d.s);
    let s = d.s;
    let c = d.tags[t as int];
    let n = a.nodes[t];
    let x = kslot(s, i);
    lemma_kend_plan_own(s, c, i);
    let p = kend_plan(s, c);
    lemma_kend_skip_same(s, c);
    lemma_kend_parts(s, c);
    lemma_kend_code(s, c);
    let acc = kend_acc(s, s, c);
    lemma_xprel_get(a, d, pend);
    lemma_xstr_get(a, d);
    assert(xperm_j(a, d, pend, i));
    assert(xslot_ok(a, d, i));
    lemma_xsr_end(x, n, x.tree == 0, pend & kbit(i) != 0u8);
    let bit = kbit(i);
    assert(1u8 & 3u8 == 1u8 && 2u8 & 3u8 == 2u8) by (bit_vector);
    assert(p.ends & 3u8 == bit);
    assert(acc.applies == (x.protected && x.initialized && x.valid));
    assert(acc.is_write == (x.active && !x.frozen));
    assert(acc.anc == x.anc);
    lemma_kwild_slots_j(a, d, i);
    let ws = kwild_slots(s);
    assert((bit & ws != 0u8) == (ws & bit != 0u8)) by (bit_vector);
    if !end_cond(n) {
        assert(!acc.go && acc.local == 0u8 && acc.foreign == 0u8);
        lemma_kapply_zero(s);
        assert(tree_end(a, t) == Out::Ok(set_node(a, t, unprotect(n))));
        lemma_xprel_unprotect(a, d, pend, t, bit);
        let pend2 = pend & !bit;
        assert(pend2 & !pend == 0u8) by (bit_vector)
            requires
                pend2 == pend & !bit,
        ;
        pend2
    } else {
        assert(n.main);
        assert(x.tree == 0);
        assert(!acc.in_wild_tree);
        assert(!acc.many);
        assert(acc.go);
        let l = local_set(a, t);
        let f = end_foreign(a, t);
        let wr = n.perm == Perm::Active;
        let lm = acc.local;
        let fm = acc.foreign;
        assert(lm == x.anc);
        assert(!s.many_exposed || kwild_slots(s) == 0u8);
        assert forall|j: int| 0 <= j < 6 implies #[trigger] xmasks_j(a, d, l, f, lm, fm, 0u8, j) by {
            lemma_xmasks_end_wt(a, d, t, i, j);
        }
        lemma_sep_end(a, t);
        assert(tapply(a, l, f, wr) is Some);
        lemma_xprel_apply(a, d, pend, l, f, wr, lm, fm, 0u8, false);
        lemma_kkept_zero(s, wr);
        let r = kapply(s, lm, fm, wr);
        lemma_kkeep_zero(r.1);
        lemma_kwrote_false(r.1);
        assert(xacc(d, lm, fm, wr, 0u8, false) == r.1);
        let b = tapply(a, l, f, wr)->Some_0;
        lemma_end_mid(a, t);
        lemma_kapply_kshape(s, lm, fm, wr);
        lemma_xrel_shape(a, d, b, r.1);
        let d2 = XDrv { s: r.1, ..d };
        assert forall|j: int| 0 <= j < 6 implies ((bit & #[trigger] kbit(j)) != 0u8) == (kslot(
            d2.s, j).chosen && d2.hold[j] == t) by {
            lemma_kshape_j(s, r.1, j);
        }
        lemma_xprel_unprotect(b, d2, pend & !fm, t, bit);
        assert(tree_end(a, t) == Out::Ok(set_node(b, t, unprotect(b.nodes[t]))));
        let pend2 = (pend & !fm) & !bit;
        assert(pend2 & !pend == 0u8) by (bit_vector)
            requires
                pend2 == (pend & !fm) & !bit,
        ;
        pend2
    }
}

/// A tag whose code tag is not an own reference is held by no slot.
pub proof fn lemma_kend_noown(a: AbsState, d: XDrv, t: nat)
    requires
        xrel(a, d),
        t < a.count,
        !(0x40u8 <= d.tags[t as int] < 0x80u8),
    ensures
        forall|j: int| 0 <= j < 6 ==> !(#[trigger] kslot(d.s, j).chosen && d.hold[j] == t),
{
    lemma_xstr_get(a, d);
    assert forall|j: int| 0 <= j < 6 implies !(#[trigger] kslot(d.s, j).chosen && d.hold[j]
        == t) by {
        if kslot(d.s, j).chosen && d.hold[j] == t {
            assert(xslot_ok(a, d, j));
            let an = kslot(d.s, j).anc;
            assert(an < 64 ==> 0x40u8 <= (0x40u8 | an) && (0x40u8 | an) < 0x80u8) by (bit_vector);
        }
    }
}

/// The plan of the end of a tag that is not an own reference: no slot ends, and when the tree
/// applies the end access, the code records it as skipped.
pub proof fn lemma_kend_plan_noown(a: AbsState, d: XDrv, t: nat)
    requires
        xrel(a, d),
        t < a.count,
        !(0x40u8 <= d.tags[t as int] < 0x80u8),
    ensures
        ({
            let p = kend_plan(d.s, d.tags[t as int]);
            &&& p.ends == 0u8
            &&& p.kind != 1
            &&& !p.is_w && !p.is_t
            &&& end_cond(a.nodes[t]) && a.nodes[t].main ==> p.skipped
        }),
{
    lemma_xstr_get(a, d);
    assert(xtag_ok(a, d, t));
    let c = d.tags[t as int];
    let p = kend_plan(d.s, c);
    assert(!(0x40u8 <= c && c < 0x80u8) ==> (c >> 6u8) != 1u8) by (bit_vector);
    assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8) by (bit_vector);
    if end_cond(a.nodes[t]) && a.nodes[t].main {
        assert(eff(a, t) == t);
        assert(c <= 0xCDu8);
        assert(t != 0) by {
            assert(root_ok(a));
        }
        assert(c != 0u8);
        assert(!(0x80u8 <= c && c < 0xC0u8));
        assert(c < 0x40u8 ==> (c >> 6u8) == 0u8 && c & 63u8 == c) by (bit_vector);
        assert(0xC0u8 <= c && c <= 0xCDu8 ==> (c >> 6u8) == 3u8) by (bit_vector);
        assert(c < 0x40u8 || (0xC0u8 <= c && c <= 0xCDu8)) by (bit_vector)
            requires
                c <= 0xCDu8,
                !(0x40u8 <= c && c < 0x80u8),
                !(0x80u8 <= c && c < 0xC0u8),
        ;
    }
}

pub proof fn lemma_tshape_refl(a: AbsState)
    ensures
        tshape(a, a),
{
    assert forall|t: nat| t < a.count implies #[trigger] same_shape(a.nodes[t], a.nodes[t])
        && a.nodes[t].exposed == a.nodes[t].exposed by {}
}

/// A protector end the code does not apply (of no slot's own reference, or of an exposure
/// slot's): the code does the skipped-end bookkeeping (if skipped) and unprotects the slots
/// holding `t`; new pending conflicts only for protected tags younger than `t`.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub proof fn lemma_xprel_end_other(a: AbsState, d: XDrv, pend: u8, t: nat, ends: u8) -> (pend2: u8)
    requires
        !d.s.lost,
        xrel(a, d),
        xprel(a, d, pend),
        fact1(a),
        fact2(a),
        fact3(a),
        t < a.count,
        t < d.tags.len(),
        !kend_plan(d.s, d.tags[t as int]).is_w,
        !kend_plan(d.s, d.tags[t as int]).is_t,
        kend_plan(d.s, d.tags[t as int]).kind != 1 || kend_plan(d.s, d.tags[t as int]).ends
            != 0u8,
        kend_plan(d.s, d.tags[t as int]).ends == ends,
        forall|j: int|
            0 <= j < 6 ==> ((ends & #[trigger] kbit(j)) != 0u8) == (kslot(d.s, j).chosen
                && d.hold[j] == t),
        tree_end(a, t) is Ok,
        end_cond(a.nodes[t]) && a.nodes[t].main ==> kend_plan(d.s, d.tags[t as int]).skipped,
    ensures
        kend(d.s, d.tags[t as int]).0 == WATCHED_OK,
        xprel(tree_end(a, t)->Ok_0, XDrv { s: kend(d.s, d.tags[t as int]).1, ..d }, pend2),
        forall|j: int|
            0 <= j < 6 && (pend2 & #[trigger] kbit(j)) != 0u8 ==> pend & kbit(j) != 0u8 || (t
                < d.hold[j] && d.hold[j] < a.count && a.nodes[d.hold[j]].protected),
{
    hide(kend);
    let s = d.s;
    let c = d.tags[t as int];
    let n = a.nodes[t];
    let p = kend_plan(s, c);
    let s1 = kend_skip(s, c);
    lemma_kend_parts(s, c);
    let acc = kend_acc(s, s1, c);
    assert(!acc.applies);
    assert(!acc.go && acc.local == 0u8 && acc.foreign == 0u8 && !acc.in_wild_tree && !acc.many);
    lemma_kapply_zero(s1);
    assert(kend(s, c).0 == WATCHED_OK);
    assert(kend(s, c).1 == kunprotect(s1, ends));
    lemma_xstr_get(a, d);
    lemma_kend_skip_kshape(s, c);
    let d1 = XDrv { s: s1, ..d };
    assert forall|j: int| 0 <= j < 6 implies ((ends & #[trigger] kbit(j)) != 0u8) == (kslot(
        d1.s, j).chosen && d1.hold[j] == t) by {
        lemma_kshape_j(s, s1, j);
    }
    if end_cond(n) && n.main {
        let l = local_set(a, t);
        let f = end_foreign(a, t);
        let wr = n.perm == Perm::Active;
        assert(tapply(a, l, f, wr) is Some);
        let b = tapply(a, l, f, wr)->Some_0;
        lemma_xprel_skip(a, d, pend, t);
        let np = pend | xnewpend(a, b, d);
        lemma_end_mid(a, t);
        lemma_xrel_shape(a, d, b, s1);
        lemma_xprel_unprotect(b, d1, np, t, ends);
        assert(tree_end(a, t) == Out::Ok(set_node(b, t, unprotect(b.nodes[t]))));
        let pend2 = np & !ends;
        assert forall|j: int| 0 <= j < 6 && (pend2 & #[trigger] kbit(j)) != 0u8 implies pend
            & kbit(j) != 0u8 || (t < d.hold[j] && d.hold[j] < a.count && a.nodes[d.hold[j]].protected) by {
            lemma_xnewpend_j(a, b, d, pend, j);
            assert(xslot_ok(a, d, j));
            let bj = kbit(j);
            assert((np & !ends) & bj != 0u8 ==> np & bj != 0u8) by (bit_vector);
        }
        pend2
    } else {
        assert(!end_cond(n));
        assert(tree_end(a, t) == Out::Ok(set_node(a, t, unprotect(n))));
        lemma_xprel_skip_nochange(a, d, pend, c);
        lemma_tshape_refl(a);
        lemma_xrel_shape(a, d, a, s1);
        lemma_xprel_unprotect(a, d1, pend, t, ends);
        let pend2 = pend & !ends;
        assert forall|j: int| 0 <= j < 6 && (pend2 & #[trigger] kbit(j)) != 0u8 implies pend
            & kbit(j) != 0u8 || (t < d.hold[j] && d.hold[j] < a.count && a.nodes[d.hold[j]].protected) by {
            let bj = kbit(j);
            assert((pend & !ends) & bj != 0u8 ==> pend & bj != 0u8) by (bit_vector);
        }
        pend2
    }
}

/// The tree's state after a protector end's access, before the unprotect.
pub open spec fn xend_mid(a: AbsState, t: nat) -> AbsState {
    if t < a.count && end_cond(a.nodes[t]) && a.nodes[t].main {
        tapply(a, local_set(a, t), end_foreign(a, t), a.nodes[t].perm == Perm::Active)->Some_0
    } else {
        a
    }
}

/// The code applies the end of `t`'s protector: `t` is `W`'s or `T`'s own reference.
pub open spec fn xend_applied(d: XDrv, t: nat) -> bool {
    t < d.tags.len() && (kend_plan(d.s, d.tags[t as int]).is_w || kend_plan(d.s,
        d.tags[t as int]).is_t)
}

/// The applied end of `W`'s or `T`'s protector keeps every exact slot exact.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xexact_end_wt(a: AbsState, d: XDrv, pend: u8, t: nat, i: int)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        t < a.count,
        t < d.tags.len(),
        0x40u8 <= d.tags[t as int] < 0x80u8,
        0 <= i < 2,
        kslot(d.s, i).chosen,
        d.hold[i] == t,
        kslot(d.s, i).anc == kbelow(d.tags[t as int]),
        kslot_of(d.s, kbelow(d.tags[t as int])) == kbit(i),
        kbelow(d.tags[t as int]) != 0u8,
        forall|j: int|
            0 <= j < 6 ==> ((kbit(i) & #[trigger] kbit(j)) != 0u8) == (kslot(d.s, j).chosen
                && d.hold[j] == t),
        tree_end(a, t) is Ok,
        !kgiveup(kend(d.s, d.tags[t as int]).0),
    ensures
        forall|j: int|
            0 <= j < 6 && #[trigger] xexact(a, d, j) ==> xexact(tree_end(a, t)->Ok_0, XDrv {
                s: kend(d.s, d.tags[t as int]).1,
                ..d
            }, j),
{
    hide(kend);
    lemma_klost(d.s);
    let s = d.s;
    let c = d.tags[t as int];
    let n = a.nodes[t];
    let x = kslot(s, i);
    lemma_kend_plan_own(s, c, i);
    let p = kend_plan(s, c);
    lemma_kend_skip_same(s, c);
    lemma_kend_parts(s, c);
    lemma_kend_code(s, c);
    let acc = kend_acc(s, s, c);
    lemma_xprel_get(a, d, pend);
    lemma_xstr_get(a, d);
    assert(xperm_j(a, d, pend, i));
    assert(xslot_ok(a, d, i));
    lemma_xsr_end(x, n, x.tree == 0, pend & kbit(i) != 0u8);
    let bit = kbit(i);
    assert(1u8 & 3u8 == 1u8 && 2u8 & 3u8 == 2u8) by (bit_vector);
    assert(p.ends & 3u8 == bit);
    lemma_kwild_slots_j(a, d, i);
    let ws = kwild_slots(s);
    assert((bit & ws != 0u8) == (ws & bit != 0u8)) by (bit_vector);
    if !end_cond(n) {
        lemma_kapply_zero(s);
        assert(tree_end(a, t) == Out::Ok(set_node(a, t, unprotect(n))));
        lemma_xexact_unprotect(a, d, pend, t, bit);
    } else {
        assert(n.main);
        assert(!acc.in_wild_tree);
        assert(!acc.many);
        let l = local_set(a, t);
        let f = end_foreign(a, t);
        let wr = n.perm == Perm::Active;
        let lm = acc.local;
        let fm = acc.foreign;
        assert(!s.many_exposed || kwild_slots(s) == 0u8);
        assert forall|j: int| 0 <= j < 6 implies #[trigger] xmasks_j(a, d, l, f, lm, fm, 0u8, j) by {
            lemma_xmasks_end_wt(a, d, t, i, j);
        }
        lemma_sep_end(a, t);
        lemma_xprel_apply(a, d, pend, l, f, wr, lm, fm, 0u8, false);
        lemma_xexact_apply(a, d, pend, l, f, wr, lm, fm, 0u8, false);
        lemma_kkept_zero(s, wr);
        let r = kapply(s, lm, fm, wr);
        lemma_kkeep_zero(r.1);
        lemma_kwrote_false(r.1);
        assert(xacc(d, lm, fm, wr, 0u8, false) == r.1);
        let b = tapply(a, l, f, wr)->Some_0;
        lemma_end_mid(a, t);
        lemma_kapply_kshape(s, lm, fm, wr);
        lemma_xrel_shape(a, d, b, r.1);
        let d2 = XDrv { s: r.1, ..d };
        assert forall|j: int| 0 <= j < 6 implies ((bit & #[trigger] kbit(j)) != 0u8) == (kslot(
            d2.s, j).chosen && d2.hold[j] == t) by {
            lemma_kshape_j(s, r.1, j);
        }
        lemma_xexact_unprotect(b, d2, pend & !fm, t, bit);
        assert(tree_end(a, t) == Out::Ok(set_node(b, t, unprotect(b.nodes[t]))));
    }
}

/// A skipped end the tree applies: the exact slots whose tags its access does not change stay
/// exact.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xexact_skip_applied(a: AbsState, d: XDrv, pend: u8, t: nat, ends: u8)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        fact1(a),
        fact2(a),
        fact3(a),
        t < a.count,
        t < d.tags.len(),
        end_cond(a.nodes[t]),
        a.nodes[t].main,
        tapply(a, local_set(a, t), end_foreign(a, t), a.nodes[t].perm == Perm::Active) is Some,
        kend_plan(d.s, d.tags[t as int]).skipped,
        forall|j: int|
            0 <= j < 6 ==> ((ends & #[trigger] kbit(j)) != 0u8) == (kslot(d.s, j).chosen
                && d.hold[j] == t),
    ensures
        ({
            let b = tapply(a, local_set(a, t), end_foreign(a, t), a.nodes[t].perm
                == Perm::Active)->Some_0;
            let d2 = XDrv { s: kunprotect(kend_skip(d.s, d.tags[t as int]), ends), ..d };
            forall|j: int|
                0 <= j < 6 && #[trigger] xexact(a, d, j) && of_node(b.nodes[d.hold[j]]) == of_node(
                    a.nodes[d.hold[j]]) ==> xexact(set_node(b, t, unprotect(b.nodes[t])), d2, j)
        }),
{
    hide(xexact);
    let s = d.s;
    let c = d.tags[t as int];
    let s1 = kend_skip(s, c);
    let d1 = XDrv { s: s1, ..d };
    let b = tapply(a, local_set(a, t), end_foreign(a, t), a.nodes[t].perm == Perm::Active)->Some_0;
    lemma_xstr_get(a, d);
    lemma_kend_skip_kshape(s, c);
    assert forall|j: int| 0 <= j < 6 implies ((ends & #[trigger] kbit(j)) != 0u8) == (kslot(
        d1.s, j).chosen && d1.hold[j] == t) by {
        lemma_kshape_j(s, s1, j);
    }
    lemma_xprel_skip(a, d, pend, t);
    let np = pend | xnewpend(a, b, d);
    lemma_end_mid(a, t);
    lemma_xrel_shape(a, d, b, s1);
    assert forall|j: int| 0 <= j < 6 && #[trigger] xexact(a, d, j) && of_node(b.nodes[d.hold[j]])
        == of_node(a.nodes[d.hold[j]]) implies xexact(b, d1, j) by {
        lemma_kend_skip_j(s, c, j);
        reveal(xexact);
    }
    lemma_xexact_unprotect(b, d1, np, t, ends);
}

/// A skipped end the tree does not apply: every exact slot stays exact.
#[verifier::spinoff_prover]
pub proof fn lemma_xexact_skip_none(a: AbsState, d: XDrv, pend: u8, t: nat, ends: u8)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        t < a.count,
        t < d.tags.len(),
        forall|j: int|
            0 <= j < 6 ==> ((ends & #[trigger] kbit(j)) != 0u8) == (kslot(d.s, j).chosen
                && d.hold[j] == t),
    ensures
        forall|j: int|
            0 <= j < 6 && #[trigger] xexact(a, d, j) ==> xexact(set_node(a, t, unprotect(
                a.nodes[t])), XDrv { s: kunprotect(kend_skip(d.s, d.tags[t as int]), ends), ..d },
                j),
{
    hide(xexact);
    let s = d.s;
    let c = d.tags[t as int];
    let s1 = kend_skip(s, c);
    let d1 = XDrv { s: s1, ..d };
    lemma_xstr_get(a, d);
    lemma_kend_skip_kshape(s, c);
    assert forall|j: int| 0 <= j < 6 implies ((ends & #[trigger] kbit(j)) != 0u8) == (kslot(
        d1.s, j).chosen && d1.hold[j] == t) by {
        lemma_kshape_j(s, s1, j);
    }
    lemma_xprel_skip_nochange(a, d, pend, c);
    lemma_tshape_refl(a);
    lemma_xrel_shape(a, d, a, s1);
    assert forall|j: int| 0 <= j < 6 && #[trigger] xexact(a, d, j) implies xexact(a, d1, j) by {
        lemma_kend_skip_j(s, c, j);
        reveal(xexact);
    }
    lemma_xexact_unprotect(a, d1, pend, t, ends);
}

/// A protector end the code skips keeps exact the exact slots whose tags the end access does
/// not change.
#[verifier::spinoff_prover]
pub proof fn lemma_xexact_end_other(a: AbsState, d: XDrv, pend: u8, t: nat, ends: u8)
    requires
        !d.s.lost,
        xrel(a, d),
        xprel(a, d, pend),
        fact1(a),
        fact2(a),
        fact3(a),
        t < a.count,
        t < d.tags.len(),
        !kend_plan(d.s, d.tags[t as int]).is_w,
        !kend_plan(d.s, d.tags[t as int]).is_t,
        kend_plan(d.s, d.tags[t as int]).kind != 1 || kend_plan(d.s, d.tags[t as int]).ends
            != 0u8,
        kend_plan(d.s, d.tags[t as int]).ends == ends,
        forall|j: int|
            0 <= j < 6 ==> ((ends & #[trigger] kbit(j)) != 0u8) == (kslot(d.s, j).chosen
                && d.hold[j] == t),
        tree_end(a, t) is Ok,
        end_cond(a.nodes[t]) && a.nodes[t].main ==> kend_plan(d.s, d.tags[t as int]).skipped,
    ensures
        forall|j: int|
            0 <= j < 6 && #[trigger] xexact(a, d, j) && of_node(xend_mid(a, t).nodes[d.hold[j]])
                == of_node(a.nodes[d.hold[j]]) ==> xexact(tree_end(a, t)->Ok_0, XDrv {
                s: kend(d.s, d.tags[t as int]).1,
                ..d
            }, j),
{
    hide(kend);
    hide(xexact);
    let s = d.s;
    let c = d.tags[t as int];
    let n = a.nodes[t];
    let s1 = kend_skip(s, c);
    lemma_kend_parts(s, c);
    let acc = kend_acc(s, s1, c);
    assert(!acc.applies);
    assert(!acc.go && acc.local == 0u8 && acc.foreign == 0u8);
    lemma_kapply_zero(s1);
    assert(kend(s, c).1 == kunprotect(s1, ends));
    if end_cond(n) && n.main {
        let b = tapply(a, local_set(a, t), end_foreign(a, t), n.perm == Perm::Active)->Some_0;
        assert(tapply(a, local_set(a, t), end_foreign(a, t), n.perm == Perm::Active) is Some);
        assert(xend_mid(a, t) == b);
        lemma_xexact_skip_applied(a, d, pend, t, ends);
        assert(tree_end(a, t) == Out::Ok(set_node(b, t, unprotect(b.nodes[t]))));
    } else {
        assert(xend_mid(a, t) == a);
        lemma_xexact_skip_none(a, d, pend, t, ends);
        assert(tree_end(a, t) == Out::Ok(set_node(a, t, unprotect(n))));
    }
}

/// The protector end event keeps exact the exact slots, if the code applies the end or the
/// end access does not change the slot's tag.
pub proof fn lemma_xexact_end(a: AbsState, d: XDrv, pend: u8, t: nat)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        fact1(a),
        fact2(a),
        fact3(a),
        t < a.count,
        tree_end(a, t) is Ok,
        !kgiveup(kend(d.s, d.tags[t as int]).0),
    ensures
        forall|j: int|
            0 <= j < 6 && #[trigger] xexact(a, d, j) && (xend_applied(d, t) || of_node(xend_mid(a,
                t).nodes[d.hold[j]]) == of_node(a.nodes[d.hold[j]])) ==> xexact(tree_end(a,
                t)->Ok_0, XDrv { s: kend(d.s, d.tags[t as int]).1, ..d }, j),
{
    lemma_klost(d.s);
    lemma_xstr_get(a, d);
    let s = d.s;
    let c = d.tags[t as int];
    if 0x40u8 <= c && c < 0x80u8 {
        let i = lemma_kend_own(a, d, t);
        lemma_kend_plan_own(s, c, i);
        if i < 2 {
            lemma_xexact_end_wt(a, d, pend, t, i);
        } else {
            lemma_kbit_nonzero(0u8, i);
            // A `Cell` slot's tag has no protector end access.
            assert(xslot_ok(a, d, i));
            lemma_xexact_end_other(a, d, pend, t, kbit(i));
        }
    } else {
        lemma_kend_noown(a, d, t);
        lemma_kend_plan_noown(a, d, t);
        assert forall|j: int| 0 <= j < 6 implies ((0u8 & #[trigger] kbit(j)) != 0u8) == (kslot(
            d.s, j).chosen && d.hold[j] == t) by {
            lemma_kbit_nonzero(0u8, j);
        }
        lemma_xexact_end_other(a, d, pend, t, 0u8);
    }
}

/// The protector end event, when the tree and the code accept it: the relation holds after it,
/// with new pending conflicts only for protected tags younger than the ended tag.
pub proof fn lemma_xprel_end(a: AbsState, d: XDrv, pend: u8, t: nat) -> (pend2: u8)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        fact1(a),
        fact2(a),
        fact3(a),
        t < a.count,
        tree_end(a, t) is Ok,
        !kgiveup(kend(d.s, d.tags[t as int]).0),
    ensures
        kend(d.s, d.tags[t as int]).0 == WATCHED_OK,
        xprel(tree_end(a, t)->Ok_0, XDrv { s: kend(d.s, d.tags[t as int]).1, ..d }, pend2),
        forall|j: int|
            0 <= j < 6 && (pend2 & #[trigger] kbit(j)) != 0u8 ==> pend & kbit(j) != 0u8 || (t
                < d.hold[j] && d.hold[j] < a.count && a.nodes[d.hold[j]].protected),
{
    lemma_klost(d.s);
    lemma_xstr_get(a, d);
    let s = d.s;
    let c = d.tags[t as int];
    if 0x40u8 <= c && c < 0x80u8 {
        let i = lemma_kend_own(a, d, t);
        lemma_kend_plan_own(s, c, i);
        if i < 2 {
            let pend2 = lemma_xprel_end_wt(a, d, pend, t, i);
            assert forall|j: int| 0 <= j < 6 && (pend2 & #[trigger] kbit(j)) != 0u8 implies pend
                & kbit(j) != 0u8 || (t < d.hold[j] && d.hold[j] < a.count && a.nodes[d.hold[j]].protected) by {
                let bj = kbit(j);
                assert(pend2 & !pend == 0u8 && pend2 & bj != 0u8 ==> pend & bj != 0u8)
                    by (bit_vector);
            }
            pend2
        } else {
            lemma_kbit_nonzero(0u8, i);
            assert(kbit(i) != 0u8);
            // A `Cell` slot's tag has no protector end access.
            assert(xslot_ok(a, d, i));
            lemma_xprel_end_other(a, d, pend, t, kbit(i))
        }
    } else {
        lemma_kend_noown(a, d, t);
        lemma_kend_plan_noown(a, d, t);
        assert forall|j: int| 0 <= j < 6 implies ((0u8 & #[trigger] kbit(j)) != 0u8) == (kslot(
            d.s, j).chosen && d.hold[j] == t) by {
            lemma_kbit_nonzero(0u8, j);
        }
        lemma_xprel_end_other(a, d, pend, t, 0u8)
    }
}

// ---------------------------------------------------------------------------------------------
// The run (theorem 16)
// ---------------------------------------------------------------------------------------------

/// The start: no slot is filled.
pub proof fn lemma_xprel_init(d: XDrv)
    requires
        xinit(d),
    ensures
        xprel(tree_init(), d, 0u8),
{
    reveal(xprel);
    let a = tree_init();
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xperm_j(a, d, 0u8, j) by {
        lemma_kbit_nonzero(0u8, j);
    }
    assert forall|q: nat| #[trigger] mtag(a, q) && a.nodes[q].perm == Perm::Active implies q
        == 0 by {}
}

/// A pending conflict is a filled slot whose tag is protected.
pub proof fn lemma_xprel_pend_prot(a: AbsState, d: XDrv, pend: u8, j: int)
    requires
        xprel(a, d, pend),
        0 <= j < 6,
        pend & kbit(j) != 0u8,
    ensures
        kslot(d.s, j).chosen,
        a.nodes[d.hold[j]].protected,
{
    lemma_xprel_get(a, d, pend);
    assert(xperm_j(a, d, pend, j));
}

pub proof fn lemma_pend_zero(pend: u8)
    requires
        pend < 64,
        forall|j: int| 0 <= j < 6 ==> (pend & #[trigger] kbit(j)) == 0u8,
    ensures
        pend == 0u8,
{
    assert(pend & kbit(0) == 0u8);
    assert(pend & kbit(1) == 0u8);
    assert(pend & kbit(2) == 0u8);
    assert(pend & kbit(3) == 0u8);
    assert(pend & kbit(4) == 0u8);
    assert(pend & kbit(5) == 0u8);
    assert(pend < 64 && pend & 1u8 == 0u8 && pend & 2u8 == 0u8 && pend & 4u8 == 0u8 && pend & 8u8
        == 0u8 && pend & 16u8 == 0u8 && pend & 32u8 == 0u8 ==> pend == 0u8) by (bit_vector);
}

/// One event the tree and the code accept: the permission relation holds after it. New
/// pending conflicts come only from protector ends, for protected tags younger than the ended
/// tag.
#[verifier::spinoff_prover]
pub proof fn lemma_xprel_step(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, pend: u8, ev: TEv,
    code: u8, d2: XDrv) -> (pend2: u8)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        fact1(a),
        fact2(a),
        fact3(a),
        xstep(ch, d, ev, code, d2),
        tree_step(a, ev) is Ok,
        code == WATCHED_OK,
        !(ev is EndProt) ==> pend == 0u8,
    ensures
        xprel(tree_step(a, ev)->Ok_0, d2, pend2),
        forall|j: int|
            0 <= j < 6 && (pend2 & #[trigger] kbit(j)) != 0u8 ==> {
                &&& ev is EndProt
                &&& d2.hold == d.hold
                &&& pend & kbit(j) != 0u8 || (ev->EndProt_0 < d.hold[j] && d.hold[j] < a.count
                    && a.nodes[d.hold[j]].protected)
            },
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(kexpose);
    hide(knb_state);
    hide(tree_access);
    lemma_xstr_get(a, d);
    assert(ti(a) && root_ok(a));
    let b = tree_step(a, ev)->Ok_0;
    match ev {
        TEv::Access(p, wr) => {
            lemma_xprel_access(a, d, p, wr);
            assert forall|j: int| 0 <= j < 6 implies (0u8 & #[trigger] kbit(j)) == 0u8 by {
                lemma_kbit_nonzero(0u8, j);
            }
            0u8
        },
        TEv::Dealloc(p) => {
            assert(tree_access(a, p, true) is Ok);
            lemma_xprel_dealloc(a, d, p);
            assert forall|j: int| 0 <= j < 6 implies (0u8 & #[trigger] kbit(j)) == 0u8 by {
                lemma_kbit_nonzero(0u8, j);
            }
            0u8
        },
        TEv::Expose(p) => {
            lemma_xprel_expose(a, d, pend, p);
            assert forall|j: int| 0 <= j < 6 implies (0u8 & #[trigger] kbit(j)) == 0u8 by {
                lemma_kbit_nonzero(0u8, j);
            }
            0u8
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_xprel_end(a, d, pend, t)
            } else {
                assert(b == a);
                assert(d2 == d);
                pend
            }
        },
        TEv::Retag(p, g) => {
            let tag = xtag(d, p);
            let rd = g.covers && !new_is_cell(g);
            let n = d.tags.len() as nat;
            let s1 = if rd {
                kaccess(d.s, tag, false, true).1
            } else {
                d.s
            };
            let d1 = XDrv { s: s1, ..d };
            let a1 = if rd {
                tree_access(a, p, false)->Ok_0
            } else {
                a
            };
            if rd {
                assert(tree_access(a, p, false) is Ok);
                lemma_xprel_access(a, d, p, false);
                lemma_access_tshape(a, p, false);
                lemma_access_ti(a, p, false);
                lemma_root_access(a, p, false);
                lemma_kaccess_kshape(d.s, tag, false, true);
                lemma_xrel_shape(a, d, a1, s1);
            } else {
                assert(d1 == d);
            }
            assert(xtag(d1, p) == tag);
            assert(b == tree_new_tag(a1, p, g));
            lemma_root_step(a, ev);
            assert(d2 == xnew(ch(n), d1, p, g, xs2(d1, p, g, ch(n))));
            lemma_xprel_new_tag(a1, d1, p, g, ch(n));
            assert forall|j: int| 0 <= j < 6 implies (0u8 & #[trigger] kbit(j)) == 0u8 by {
                lemma_kbit_nonzero(0u8, j);
            }
            0u8
        },
    }
}

/// Whether event `ev` keeps slot `j` exact: unless it is a protector end the code skips whose
/// access changes the slot's tag.
pub open spec fn xkeeps(a: AbsState, d: XDrv, ev: TEv, j: int) -> bool {
    match ev {
        TEv::EndProt(t) => xend_applied(d, t) || of_node(xend_mid(a, t).nodes[d.hold[j]])
            == of_node(a.nodes[d.hold[j]]),
        // An empty exposure slot may take a `Cell`, whose node no slot node is.
        TEv::Retag(..) => kslot(d.s, j).chosen || j < 2,
        _ => true,
    }
}

/// One event the tree and the code accept keeps the exact slots exact (`xkeeps`), and a slot a
/// retag fills is exact.
#[verifier::spinoff_prover]
pub proof fn lemma_xexact_step(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, pend: u8, ev: TEv,
    code: u8, d2: XDrv)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        fact1(a),
        fact2(a),
        fact3(a),
        xstep(ch, d, ev, code, d2),
        tree_step(a, ev) is Ok,
        code == WATCHED_OK,
        !(ev is EndProt) ==> pend == 0u8,
    ensures
        forall|j: int|
            0 <= j < 6 && #[trigger] xexact(a, d, j) && xkeeps(a, d, ev, j) ==> xexact(tree_step(a,
                ev)->Ok_0, d2, j),
        forall|j: int|
            0 <= j < 6 && kslot(d2.s, j).chosen && !kslot(d.s, j).chosen && (j < 2 || d2.s.cell
                & kbit(j) == 0u8) ==> #[trigger] xexact(tree_step(a, ev)->Ok_0, d2, j),
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(kexpose);
    hide(knb_state);
    hide(tree_access);
    hide(xexact);
    lemma_xstr_get(a, d);
    assert(ti(a) && root_ok(a));
    let b = tree_step(a, ev)->Ok_0;
    match ev {
        TEv::Access(p, wr) => {
            lemma_xprel_access(a, d, p, wr);
            assert forall|j: int| 0 <= j < 6 && kslot(d2.s, j).chosen && !kslot(d.s, j).chosen
                implies #[trigger] xexact(b, d2, j) by {
                lemma_kaccess_kshape(d.s, xtag(d, p), wr, true);
                lemma_kshape_j(d.s, d2.s, j);
            }
        },
        TEv::Dealloc(p) => {
            assert(tree_access(a, p, true) is Ok);
            lemma_xprel_dealloc(a, d, p);
            assert forall|j: int| 0 <= j < 6 && kslot(d2.s, j).chosen && !kslot(d.s, j).chosen
                implies #[trigger] xexact(b, d2, j) by {
                lemma_kdealloc_kshape(d.s, xtag(d, p), true);
                lemma_kshape_j(d.s, d2.s, j);
            }
        },
        TEv::Expose(p) => {
            lemma_xexact_expose(a, d, p);
            assert forall|j: int| 0 <= j < 6 && kslot(d2.s, j).chosen && !kslot(d.s, j).chosen
                implies #[trigger] xexact(b, d2, j) by {
                lemma_kexpose_cases_eq(d.s, xtag(d, p), j);
            }
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_xexact_end(a, d, pend, t);
                assert forall|j: int| 0 <= j < 6 && kslot(d2.s, j).chosen && !kslot(d.s, j).chosen
                    implies #[trigger] xexact(b, d2, j) by {
                    lemma_kend_kshape(d.s, d.tags[t as int]);
                    lemma_kshape_j(d.s, d2.s, j);
                }
            } else {
                assert(b == a);
                assert(d2 == d);
            }
        },
        TEv::Retag(p, g) => {
            let tag = xtag(d, p);
            let rd = g.covers && !new_is_cell(g);
            let n = d.tags.len() as nat;
            let s1 = if rd {
                kaccess(d.s, tag, false, true).1
            } else {
                d.s
            };
            let d1 = XDrv { s: s1, ..d };
            let a1 = if rd {
                tree_access(a, p, false)->Ok_0
            } else {
                a
            };
            if rd {
                assert(tree_access(a, p, false) is Ok);
                lemma_xprel_access(a, d, p, false);
                lemma_access_tshape(a, p, false);
                lemma_access_ti(a, p, false);
                lemma_root_access(a, p, false);
                lemma_kaccess_kshape(d.s, tag, false, true);
                lemma_xrel_shape(a, d, a1, s1);
            } else {
                assert(d1 == d);
            }
            assert(xtag(d1, p) == tag);
            assert(b == tree_new_tag(a1, p, g));
            lemma_root_step(a, ev);
            assert(d2 == xnew(ch(n), d1, p, g, xs2(d1, p, g, ch(n))));
            lemma_xprel_new_tag(a1, d1, p, g, ch(n));
            assert forall|j: int| 0 <= j < 6 && kslot(d2.s, j).chosen && !kslot(d.s, j).chosen && (j
                < 2 || d2.s.cell & kbit(j) == 0u8) implies #[trigger] xexact(b, d2, j) by {
                if rd {
                    lemma_kshape_j(d.s, s1, j);
                }
                lemma_xnb_picks(d1, p, g, ch(n));
                lemma_xnb_state(d1, p, g, ch(n), j);
                reveal(fill_fn);
                assert(kpick(xpl(d1, p, g, ch(n)), j));
                let pl = xpl(d1, p, g, ch(n));
                if j >= 2 {
                    let pk = pl.picked;
                    let cm: u8 = if pl.is_cell { 0xFFu8 } else { 0u8 };
                    let c0 = d1.s.cell;
                    let bj = kbit(j);
                    lemma_kbit_nonzero(0u8, j);
                    assert(pk & bj != 0u8);
                    assert((((pk & cm) | (!pk & c0)) & bj != 0u8) == (cm != 0u8)) by (bit_vector)
                        requires
                            pk & bj != 0u8,
                            cm == 0u8 || cm == 0xFFu8,
                            bj == 1u8 || bj == 2u8 || bj == 4u8 || bj == 8u8 || bj == 16u8 || bj
                                == 32u8,
                    ;
                }
            }
        },
    }
}

/// Slot `j`'s pending conflict comes from the protector end at event `i`, of a tag older than
/// the slot's tag `x`, while `x` was protected.
pub open spec fn xpend_from(evs: Seq<TEv>, i: int, k: int, x: nat) -> bool {
    &&& 0 <= i < k
    &&& evs[i] is EndProt
    &&& evs[i]->EndProt_0 < x
    &&& prot_at(evs, i, x)
}

pub open spec fn xpend_hist(evs: Seq<TEv>, tr: Seq<XDrv>, k: int, pend: u8) -> bool {
    forall|j: int|
        0 <= j < 6 && (pend & #[trigger] kbit(j)) != 0u8 ==> exists|i: int|
            #[trigger] xpend_from(evs, i, k, tr[k].hold[j])
}

/// A5: at an event that is not a protector end, no conflict is pending.
pub proof fn lemma_xpend_zero(evs: Seq<TEv>, tr: Seq<XDrv>, k: int, pend: u8)
    requires
        a5_frames(evs),
        0 <= k < evs.len(),
        !(evs[k] is EndProt),
        tree_ok(evs.take(k)),
        xprel(tree_run(evs.take(k))->Ok_0, tr[k], pend),
        xpend_hist(evs, tr, k, pend),
    ensures
        pend == 0u8,
{
    lemma_xprel_get(tree_run(evs.take(k))->Ok_0, tr[k], pend);
    assert forall|j: int| 0 <= j < 6 implies (pend & #[trigger] kbit(j)) == 0u8 by {
        if pend & kbit(j) != 0u8 {
            let x = tr[k].hold[j];
            let i = choose|i: int| #[trigger] xpend_from(evs, i, k, x);
            lemma_a5_unprotected(evs, i, k, x);
            lemma_xprel_pend_prot(tree_run(evs.take(k))->Ok_0, tr[k], pend, j);
        }
    }
    lemma_pend_zero(pend);
}

/// Theorem 16 (Part E, phase 2: the permissions). Take any run of the code (any choices of the
/// slots), on events with pointers created from integers that follow Kani's frames (A5), and
/// any prefix of it that the tree accepts and on which the code reports nothing. Then every
/// slot's permission is its tag's (`xprel`): exactly, or Disabled-and-not-initialized in the
/// tree where the code has `maybe_disabled` (more damaged, `dmg_le`, in a wildcard tree), with
/// the skipped-end flags, except for pending conflicts: a slot whose tag a skipped protector end
/// made conflicted, protected and younger than the ended tag, until its own end in the same
/// return.
pub proof fn theorem_kperm(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    k: nat) -> (pend: u8)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        k <= evs.len(),
        tree_ok(evs.take(k as int)),
        forall|m: int| 0 <= m < k ==> #[trigger] codes[m] == WATCHED_OK,
    ensures
        xprel(tree_run(evs.take(k as int))->Ok_0, tr[k as int], pend),
        xpend_hist(evs, tr, k as int, pend),
    decreases k,
{
    if k == 0 {
        assert(evs.take(0) =~= Seq::<TEv>::empty());
        lemma_xprel_init(tr[0]);
        assert forall|j: int| 0 <= j < 6 implies (0u8 & #[trigger] kbit(j)) == 0u8 by {
            lemma_kbit_nonzero(0u8, j);
        }
        0u8
    } else {
        let cur = evs.take(k as int);
        let pre = evs.take(k - 1);
        assert(cur.drop_last() =~= pre);
        assert(cur.last() == evs[k - 1]);
        lemma_tree_prefix(cur);
        let pend = theorem_kperm(ch, evs, tr, codes, (k - 1) as nat);
        theorem_kstruct(ch, evs, tr, codes, (k - 1) as nat);
        let j = (k - 1) as int;
        let a = tree_run(pre)->Ok_0;
        theorem_facts(pre);
        theorem_fact3(pre);
        assert(xstep(ch, tr[j], evs[j], codes[j], tr[j + 1]));
        assert(j + 1 == k as int);
        assert(codes[j] == WATCHED_OK);
        if !(evs[j] is EndProt) {
            lemma_xpend_zero(evs, tr, j, pend);
        }
        let pend2 = lemma_xprel_step(ch, a, tr[j], pend, evs[j], codes[j], tr[k as int]);
        assert forall|jj: int| 0 <= jj < 6 && (pend2 & #[trigger] kbit(jj)) != 0u8 implies exists|
            i: int| #[trigger] xpend_from(evs, i, k as int, tr[k as int].hold[jj]) by {
            if pend & kbit(jj) != 0u8 {
                let i = choose|i: int| #[trigger] xpend_from(evs, i, j, tr[j].hold[jj]);
                assert(xpend_from(evs, i, k as int, tr[k as int].hold[jj]));
            } else {
                assert(prot_at(evs, j, tr[j].hold[jj]));
                assert(xpend_from(evs, j, k as int, tr[k as int].hold[jj]));
            }
        }
        pend2
    }
}

/// Theorem 17 (the wildcard decision on runs: candidacy exact or flagged). In a run as in
/// theorem 16, at a wildcard access (through a pointer created from an integer, `t = 0`, or from
/// wildcard tree `t`) where the code does not give up (`many_exposed`, `unknown_exposed` and the
/// `maybe_disabled` flag of every exposed slot outside the source tree are clear), the premise
/// of theorem 15 holds: every exposed slot outside the source tree has its tag's candidacy. So
/// the code's decision is the tree's, as theorem 15 states.
pub proof fn theorem_kwild_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<
    u8>, k: nat, t: u8, wr: bool)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        k < evs.len(),
        !(evs[k as int] is EndProt),
        tree_ok(evs.take(k as int)),
        forall|m: int| 0 <= m < k ==> #[trigger] codes[m] == WATCHED_OK,
        t <= tr[k as int].s.tree_count,
        !tr[k as int].s.many_exposed,
        !tr[k as int].s.unknown_exposed,
        kmaybe_disabled(tr[k as int].s) & kexposed(tr[k as int].s) & !xown(tr[k as int], t)
            == 0u8,
    ensures
        xdec_pre(tree_run(evs.take(k as int))->Ok_0, tr[k as int], t, wr),
{
    let pend = theorem_kperm(ch, evs, tr, codes, k);
    theorem_kstruct(ch, evs, tr, codes, k);
    lemma_xpend_zero(evs, tr, k as int, pend);
    lemma_xcand_from_prel(tree_run(evs.take(k as int))->Ok_0, tr[k as int], xown(tr[k as int], t),
        wr);
}

} // verus!
