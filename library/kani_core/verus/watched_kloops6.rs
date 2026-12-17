// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Several loops and nested loops with exposure slots (`k >= 1`), without pointers created from
//! integers: the exposure slots' permission bits along the check's runs.
//!
//! A head takes the exposure slots from its snapshot, so along a path that enters several loops
//! the check's exposure slots keep permission bits from an earlier state, which may differ from
//! the unrolled run's. A later head's check still reads them. This module relates each filled
//! exposure slot of the check to the node of its tag in the tree (`ce_ok`): the slot has the
//! head's consistency and its node's protector, and the node of a conflicted slot rejects a local
//! write. A step of the tree keeps the relation, whether the check takes the same step or none.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{WatchedSlot, step_fn, fill_fn, unprotect_fn, slot_empty_fn, WATCHED_OK,
    WATCHED_UNKNOWN_TAG};
use crate::watched_compose::{slot_ok, slot_node, slot_perm, kind_of, no_int, no_int_ev};
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kloop::*;
use crate::watched_kloopr::*;
use crate::watched_kwild::*;
use crate::watched_kperm::*;
use crate::watched_kcompose::{lemma_kend_parts, kpick};
use crate::watched_kinst::*;
use crate::watched_knoexp::all_main;
use crate::watched_kcontract::*;
use crate::watched_kcontract6::*;
use crate::watched_compose::lemma_slot_nofill;
use crate::watched_kcontractr::*;
use crate::watched_kcontract6r::{kmix, lemma_kconst_run, lemma_chead_hold6, lemma_xhold_run6};
use crate::watched_kwt::lemma_nolost_run;
use crate::watched_kframes::lemma_run_step;
use crate::watched_kloops::*;
use crate::watched_kloopsr::lemma_all_main_run;

verus! {

// =============================================================================================
// One exposure slot against its tag's node
// =============================================================================================

/// What the head's consistency (`khc`) needs of a slot besides `kraw2`'s rule for `active`.
pub open spec fn khc12(y: WatchedSlot) -> bool {
    &&& y.conflicted ==> y.protected && !y.active && !y.frozen
    &&& y.interior && !y.active ==> !y.frozen
}

/// A filled exposure slot `y` of the check against the node `n` of its tag: the head's
/// consistency, the node's protector, and the node of a conflicted slot rejects a local write.
pub open spec fn ce_ok(y: WatchedSlot, n: WNode) -> bool {
    &&& khc12(y)
    &&& y.protected == n.protected
    &&& y.conflicted ==> w_local(n, true) is None
}

pub proof fn lemma_khc_of12(y: WatchedSlot)
    requires
        khc12(y),
        kraw2(y),
    ensures
        khc(y),
{
}

/// A step the tree accepts keeps a node's protector and `Cell`-ness, and a node that rejects a
/// local write still rejects one after it.
pub proof fn lemma_wlocal_none_step(n: WNode, k: K, wr: bool)
    requires
        wn_ok(n),
        kstep(n, k, wr) is Some,
    ensures
        kstep(n, k, wr)->Some_0.protected == n.protected,
        kstep(n, k, wr)->Some_0.cell == n.cell,
        w_local(n, true) is None ==> w_local(kstep(n, k, wr)->Some_0, true) is None,
{
    match k {
        K::L => {
            match n.perm {
                Perm::Disabled => {},
                Perm::Frozen => {},
                Perm::Active => {},
                Perm::Reserved { conflicted, interior } => {},
            }
        },
        K::F => {
            match n.perm {
                Perm::Disabled => {},
                Perm::Frozen => {},
                Perm::Active => {},
                Perm::Reserved { conflicted, interior } => {},
            }
        },
        K::N => {},
    }
}

/// A step of the node alone (an event the check skips) keeps `ce_ok`.
pub proof fn lemma_ce_node(y: WatchedSlot, n: WNode, k: K, wr: bool)
    requires
        ce_ok(y, n),
        wn_ok(n),
        kstep(n, k, wr) is Some,
    ensures
        ce_ok(y, kstep(n, k, wr)->Some_0),
{
    lemma_wlocal_none_step(n, k, wr);
}

/// An access keeps the head's consistency of a slot, unless it writes locally to a conflicted
/// slot.
pub proof fn lemma_khc12_step(y: WatchedSlot, l: bool, f: bool, wr: bool)
    requires
        khc12(y),
        !(y.conflicted && l && wr),
    ensures
        khc12(step_fn(y, l, f, wr)),
{
}

/// The slot and its node take the same access, which the tree accepts: `ce_ok` is kept. The
/// node of a conflicted slot rejects the local write that would break the head's consistency;
/// a slot becomes conflicted by a foreign read of its protected node, after which that node
/// rejects a local write.
pub proof fn lemma_ce_joint(y: WatchedSlot, n: WNode, l: bool, f: bool, wr: bool)
    requires
        ce_ok(y, n),
        wn_ok(n),
        !(l && f),
        kstep(n, kind_of(l, f), wr) is Some,
    ensures
        ce_ok(step_fn(y, l, f, wr), kstep(n, kind_of(l, f), wr)->Some_0),
        khc12(step_fn(y, l, f, wr)),
{
    let k = kind_of(l, f);
    let y2 = step_fn(y, l, f, wr);
    lemma_wlocal_none_step(n, k, wr);
    if y.conflicted && l && wr {
        assert(k is L);
        assert(w_local(n, true) is None);
        assert(false);
    }
    lemma_khc12_step(y, l, f, wr);
    if !y.conflicted && y2.conflicted {
        assert(!wr && f && y.valid && y.protected);
        assert(k is F);
        assert(n.protected);
        match n.perm {
            Perm::Disabled => {},
            Perm::Frozen => {},
            Perm::Active => {
                assert(n.initialized);
                assert(false);
            },
            Perm::Reserved { conflicted, interior } => {},
        }
    }
}

/// The end of the slot's tag's protector, in the slot and in the node.
pub proof fn lemma_ce_unprotect(y: WatchedSlot, m: WNode)
    requires
        khc12(y),
        !m.protected,
    ensures
        ce_ok(unprotect_fn(y, true), m),
        khc12(unprotect_fn(y, true)),
{
}

/// Bookkeeping keeps `ce_ok`.
pub proof fn lemma_ce_book(y: WatchedSlot, y2: WatchedSlot, n: WNode)
    requires
        kbook(y, y2),
    ensures
        khc12(y) ==> khc12(y2),
        ce_ok(y, n) ==> ce_ok(y2, n),
{
}

/// A slot a retag fills has the head's consistency, and `ce_ok` against a node with its
/// protector.
pub proof fn lemma_ce_fill(x: WatchedSlot, anc: u8, tree: u8, covers: bool, interior: bool,
    is_shared: bool, is_protected: bool, is_strong: bool, aw: bool, n: WNode)
    requires
        interior ==> !is_shared,
    ensures
        ({
            let y = fill_fn(x, true, anc, tree, covers, interior, is_shared, is_protected,
                is_strong, aw);
            &&& y.chosen
            &&& khc12(y)
            &&& n.protected == is_protected ==> ce_ok(y, n)
        }),
{
    reveal(fill_fn);
}

// =============================================================================================
// The check's exposure slots against the tree
// =============================================================================================

/// Exposure slot `j` of the check against the tree `a`: a filled slot holds a tag of the tree,
/// whose `Cell`-ness its `cell` bit gives; it has the head's consistency, and, unless it holds a
/// `Cell` (which no access changes), `ce_ok` against its tag's node.
pub open spec fn ce_j(a: AbsState, d: XDrv, j: int) -> bool {
    let y = kslot(d.s, j);
    let h = d.hold[j];
    y.chosen ==> {
        &&& h < a.count
        &&& a.nodes[h].cell == (d.s.cell & kbit(j) != 0u8)
        &&& khc12(y)
        &&& !a.nodes[h].cell ==> ce_ok(y, of_node(a.nodes[h]))
    }
}

pub open spec fn cE(a: AbsState, d: XDrv) -> bool {
    forall|j: int| 2 <= j < 6 ==> #[trigger] ce_j(a, d, j)
}

/// The check's filled exposure slots have the head's consistency.
pub proof fn lemma_ce_khc(a: AbsState, d: XDrv, j: int)
    requires
        cE(a, d),
        2 <= j < 6,
        kslot(d.s, j).chosen,
        kraw2(kslot(d.s, j)),
    ensures
        khc(kslot(d.s, j)),
{
    assert(ce_j(a, d, j));
    lemma_khc_of12(kslot(d.s, j));
}

pub proof fn lemma_ti_wn(a: AbsState, h: nat)
    requires
        ti(a),
        h < a.count,
    ensures
        wn_ok(of_node(a.nodes[h])),
        a.nodes.dom().contains(h),
{
    reveal(ti);
    assert(node_ok(a.nodes[h]));
}

pub proof fn lemma_ti_dom(a: AbsState)
    requires
        ti(a),
    ensures
        forall|x: nat| x < a.count ==> #[trigger] a.nodes.dom().contains(x),
{
    reveal(ti);
}

/// A tree with the same nodes.
pub proof fn lemma_ce_same_nodes(a: AbsState, b: AbsState, d: XDrv)
    requires
        cE(a, d),
        b.count == a.count,
        b.nodes == a.nodes,
    ensures
        cE(b, d),
{
    assert forall|j: int| 2 <= j < 6 implies #[trigger] ce_j(b, d, j) by {
        assert(ce_j(a, d, j));
    }
}

/// The tree applies an access that the check does not take: the check's exposure slots keep
/// `ce_j`.
pub proof fn lemma_ce_tapply(a: AbsState, d: XDrv, l: ISet<nat>, f: ISet<nat>, wr: bool)
    requires
        cE(a, d),
        ti(a),
        tapply(a, l, f, wr) is Some,
    ensures
        cE(tapply(a, l, f, wr)->Some_0, d),
        tapply(a, l, f, wr)->Some_0.count == a.count,
        forall|x: nat| x < a.count ==> #[trigger] tapply(a, l, f, wr)->Some_0.nodes.dom().contains(
            x),
{
    let b = tapply(a, l, f, wr)->Some_0;
    lemma_tapply(a, l, f, wr);
    assert forall|j: int| 2 <= j < 6 implies #[trigger] ce_j(b, d, j) by {
        assert(ce_j(a, d, j));
        let y = kslot(d.s, j);
        let h = d.hold[j];
        if y.chosen {
            lemma_xtree_step(a, l, f, wr, h);
            assert(b.nodes[h].cell == a.nodes[h].cell);
            if !a.nodes[h].cell {
                lemma_ti_wn(a, h);
                lemma_ce_node(y, of_node(a.nodes[h]), kof(l, f, h), wr);
            }
        }
    }
}

/// A tree that changes only the node of a tag no filled exposure slot holds.
pub proof fn lemma_ce_set_other(a: AbsState, d: XDrv, t: nat, m: Node)
    requires
        cE(a, d),
        forall|x: nat| x < a.count ==> #[trigger] a.nodes.dom().contains(x),
        forall|j: int| 2 <= j < 6 && #[trigger] kslot(d.s, j).chosen ==> d.hold[j] != t,
    ensures
        cE(set_node(a, t, m), d),
{
    let b = set_node(a, t, m);
    assert forall|j: int| 2 <= j < 6 implies #[trigger] ce_j(b, d, j) by {
        assert(ce_j(a, d, j));
        let h = d.hold[j];
        if kslot(d.s, j).chosen {
            assert(a.nodes.dom().contains(h));
            assert(b.nodes[h] == a.nodes[h]);
        }
    }
}

/// A tree that changes only the exposure of a node.
pub proof fn lemma_ce_set_exposed(a: AbsState, d: XDrv, t: nat)
    requires
        cE(a, d),
        ti(a),
        t < a.count,
    ensures
        cE(set_node(a, t, Node { exposed: true, ..a.nodes[t] }), d),
{
    let b = set_node(a, t, Node { exposed: true, ..a.nodes[t] });
    assert forall|j: int| 2 <= j < 6 implies #[trigger] ce_j(b, d, j) by {
        assert(ce_j(a, d, j));
        let h = d.hold[j];
        if kslot(d.s, j).chosen {
            lemma_ti_wn(a, h);
            if h != t {
                assert(b.nodes[h] == a.nodes[h]);
            }
            assert(of_node(b.nodes[h]) == of_node(a.nodes[h]));
            assert(b.nodes[h].cell == a.nodes[h].cell);
        }
    }
}

/// A tree with a new node.
pub proof fn lemma_ce_add(a: AbsState, d: XDrv, m: Node)
    requires
        cE(a, d),
        ti(a),
    ensures
        cE(add_node(a, m), d),
{
    let b = add_node(a, m);
    assert forall|j: int| 2 <= j < 6 implies #[trigger] ce_j(b, d, j) by {
        assert(ce_j(a, d, j));
        let h = d.hold[j];
        if kslot(d.s, j).chosen {
            lemma_ti_wn(a, h);
            assert(b.nodes[h] == a.nodes[h]);
        }
    }
}

/// The access of a step of the tree, through a pointer of the allocation's tree.
pub proof fn lemma_ce_tree_access(a: AbsState, d: XDrv, p: TPtr, wr: bool)
    requires
        cE(a, d),
        ti(a),
        all_main(a),
        !(p is Int),
        tree_access(a, p, wr) is Ok,
    ensures
        cE(tree_access(a, p, wr)->Ok_0, d),
        tree_access(a, p, wr)->Ok_0.count == a.count,
{
    match p {
        TPtr::Tag(e) => {
            assert(e < a.count);
            lemma_main_sets(a, e, e);
            let x = eff(a, e);
            assert(a.nodes[x].main);
            lemma_ce_tapply(a, d, local_set(a, x), foreign_set(a, x), wr);
        },
        TPtr::Int => {},
        TPtr::Unknown => {},
    }
}

/// A step of the tree that the check does not take, other than the protector end of a tag that a
/// filled exposure slot holds: the check's exposure slots keep `ce_j`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_ce_tree_step(a: AbsState, d: XDrv, ev: TEv)
    requires
        cE(a, d),
        ti(a),
        all_main(a),
        no_int_ev(ev),
        tree_step(a, ev) is Ok,
        ev is EndProt ==> forall|j: int|
            2 <= j < 6 && #[trigger] kslot(d.s, j).chosen ==> d.hold[j] != ev->EndProt_0,
    ensures
        cE(tree_step(a, ev)->Ok_0, d),
{
    hide(tree_access);
    match ev {
        TEv::Access(p, wr) => {
            lemma_ce_tree_access(a, d, p, wr);
        },
        TEv::Dealloc(p) => {
            assert(tree_access(a, p, true) is Ok);
            lemma_ce_tree_access(a, d, p, true);
        },
        TEv::Retag(p, g) => {
            let rd = g.covers && !new_is_cell(g);
            let b = if rd {
                tree_access(a, p, false)->Ok_0
            } else {
                a
            };
            if rd {
                assert(tree_access(a, p, false) is Ok);
                lemma_ce_tree_access(a, d, p, false);
            }
            lemma_cread_tree(a, b, p, g);
            match p {
                TPtr::Tag(q) => {
                    if q < b.count {
                        lemma_ce_add(b, d, new_node(b, Some(q), b.count, g));
                    }
                },
                TPtr::Int => {},
                TPtr::Unknown => {},
            }
        },
        TEv::EndProt(t) => {
            lemma_ti_dom(a);
            if t < a.count {
                let n = a.nodes[t];
                if !end_cond(n) {
                    lemma_ce_set_other(a, d, t, unprotect(n));
                } else {
                    let l = local_set(a, t);
                    let f = end_foreign(a, t);
                    let w = n.perm == Perm::Active;
                    assert(tapply(a, l, f, w) is Some);
                    let b = tapply(a, l, f, w)->Some_0;
                    lemma_ce_tapply(a, d, l, f, w);
                    lemma_ce_set_other(b, d, t, unprotect(b.nodes[t]));
                }
            }
        },
        TEv::Expose(p) => {
            match p {
                TPtr::Tag(e) => {
                    if e < a.count {
                        lemma_ce_set_exposed(a, d, e);
                    } else {
                        lemma_ce_same_nodes(a, tree_step(a, ev)->Ok_0, d);
                    }
                },
                TPtr::Int => {},
                TPtr::Unknown => {
                    lemma_ce_same_nodes(a, tree_step(a, ev)->Ok_0, d);
                },
            }
        },
    }
}

/// The tree's events `b..l` that the check does not take (iterations the path skips), with no
/// protector end of a tag older than `b` (hypothesis L2): the check's exposure slots keep `ce_j`.
pub proof fn lemma_ce_tree_run(evs: Seq<TEv>, b: int, l: int, d: XDrv)
    requires
        no_int(evs),
        0 <= b <= l <= evs.len(),
        tree_ok(evs.take(l)),
        cl2(evs, b as nat, l as nat),
        cE(tree_run(evs.take(b))->Ok_0, d),
    ensures
        cE(tree_run(evs.take(l))->Ok_0, d),
    decreases l - b,
{
    if l > b {
        let ab = tree_run(evs.take(b))->Ok_0;
        let u = l - 1;
        lemma_tree_take_ok(evs, u, l);
        assert(cl2(evs, b as nat, u as nat));
        lemma_ce_tree_run(evs, b, u, d);
        lemma_run_step(evs, u);
        lemma_all_main_run(evs, u);
        let a = tree_run(evs.take(u))->Ok_0;
        assert(no_int_ev(evs[u]));
        if evs[u] is EndProt {
            let t = evs[u]->EndProt_0;
            assert(t >= ab.count);
            assert forall|j: int| 2 <= j < 6 && #[trigger] kslot(d.s, j).chosen implies d.hold[j]
                != t by {
                assert(ce_j(ab, d, j));
            }
        }
        lemma_ce_tree_step(a, d, evs[u]);
    }
}

// =============================================================================================
// The check's steps, against the unrolled run's
// =============================================================================================

/// What `crel6` and `cE` give of a filled exposure slot `j` of the check: the unrolled run's
/// slot `j` is filled with the same tag, which the check knows, and has the same `cell` bit.
pub proof fn lemma_ce_glue(a: AbsState, dc: XDrv, dk: XDrv, j: int)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
        cE(a, dk),
        2 <= j < 6,
        kslot(dk.s, j).chosen,
    ensures
        kslot(dc.s, j).chosen,
        dc.hold[j] == dk.hold[j],
        dk.hold[j] < a.count,
        (dc.s.cell & kbit(j) != 0u8) == (dk.s.cell & kbit(j) != 0u8),
        (dk.s.cell & kbit(j) != 0u8) == a.nodes[dk.hold[j]].cell,
        clive(dk, dk.hold[j]),
{
    lemma_crel6_get(a, dc, dk, 0);
    assert(crel_eslot(dc, dk, j));
    assert(ce_j(a, dk, j));
    lemma_cctx_get(a, dc);
    lemma_xstr_get(a, dc);
    assert(xslot_ok(a, dc, j));
}

/// The masks `lm`, `fm` of an access of the check agree on its filled exposure slots that hold no
/// `Cell` with the tree's sets `l`, `f`.
pub open spec fn ce_masks(d: XDrv, l: ISet<nat>, f: ISet<nat>, lm: u8, fm: u8) -> bool {
    forall|j: int|
        2 <= j < 6 && #[trigger] kslot(d.s, j).chosen && d.s.cell & kbit(j) == 0u8 ==> {
            &&& kind_of(lm & kbit(j) != 0u8, fm & kbit(j) != 0u8) == kof(l, f, d.hold[j])
            &&& !(lm & kbit(j) != 0u8 && fm & kbit(j) != 0u8)
        }
}

/// The check and the tree take the same access.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_ce_kapply(a: AbsState, d: XDrv, l: ISet<nat>, f: ISet<nat>, lm: u8, fm: u8,
    wr: bool)
    requires
        cE(a, d),
        ti(a),
        tapply(a, l, f, wr) is Some,
        kapply(d.s, lm, fm, wr).0 == WATCHED_OK,
        ce_masks(d, l, f, lm, fm),
    ensures
        cE(tapply(a, l, f, wr)->Some_0, XDrv { s: kapply(d.s, lm, fm, wr).1, ..d }),
        kapply(d.s, lm, fm, wr).1.cell == d.s.cell,
        forall|j: int|
            0 <= j < 6 ==> #[trigger] kslot(kapply(d.s, lm, fm, wr).1, j).chosen == kslot(d.s,
                j).chosen,
{
    hide(kapply);
    hide(step_fn);
    hide(ce_ok);
    hide(khc12);
    let b = tapply(a, l, f, wr)->Some_0;
    let r = kapply(d.s, lm, fm, wr);
    let d2 = XDrv { s: r.1, ..d };
    lemma_tapply(a, l, f, wr);
    lemma_kapply_j(d.s, lm, fm, wr, 0);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot(r.1, j).chosen == kslot(d.s,
        j).chosen by {
        lemma_kapply_chosen(d.s, lm, fm, wr, j);
    }
    assert forall|j: int| 2 <= j < 6 implies #[trigger] ce_j(b, d2, j) by {
        assert(ce_j(a, d, j));
        lemma_kapply_j(d.s, lm, fm, wr, j);
        let y = kslot(d.s, j);
        let h = d.hold[j];
        let nc = d.s.cell & kbit(j) == 0u8;
        let lj = y.chosen && lm & kbit(j) != 0u8 && nc;
        let fj = y.chosen && fm & kbit(j) != 0u8 && nc;
        assert(kslot(r.1, j) == step_fn(y, lj, fj, wr));
        lemma_kapply_chosen(d.s, lm, fm, wr, j);
        if y.chosen {
            lemma_xtree_step(a, l, f, wr, h);
            assert(b.nodes[h].cell == a.nodes[h].cell);
            if nc {
                lemma_ti_wn(a, h);
                assert(kind_of(lj, fj) == kof(l, f, h));
                lemma_ce_joint(y, of_node(a.nodes[h]), lj, fj, wr);
            } else {
                lemma_khc12_step(y, lj, fj, wr);
            }
        }
    }
}

/// Bookkeeping of the check's state that keeps every exposure slot's bits (`kbook`) and the
/// `cell` bits.
pub proof fn lemma_ce_kbook(a: AbsState, d: XDrv, s2: KState)
    requires
        cE(a, d),
        forall|j: int| 2 <= j < 6 ==> kbook(#[trigger] kslot(d.s, j), kslot(s2, j)),
        s2.cell == d.s.cell,
    ensures
        cE(a, XDrv { s: s2, ..d }),
{
    let d2 = XDrv { s: s2, ..d };
    assert forall|j: int| 2 <= j < 6 implies #[trigger] ce_j(a, d2, j) by {
        assert(ce_j(a, d, j));
        assert(kbook(kslot(d.s, j), kslot(s2, j)));
        if kslot(d.s, j).chosen {
            lemma_ce_book(kslot(d.s, j), kslot(s2, j), of_node(a.nodes[d.hold[j]]));
        }
    }
}

/// `kwrote` is bookkeeping.
pub proof fn lemma_kwrote_kbook(s: KState, w: bool)
    ensures
        forall|j: int| 2 <= j < 6 ==> kbook(#[trigger] kslot(s, j), kslot(kwrote(s, w), j)),
        kwrote(s, w).cell == s.cell,
{
    assert forall|j: int| 2 <= j < 6 implies kbook(#[trigger] kslot(s, j), kslot(kwrote(s, w),
        j)) by {
        lemma_kwrote_j(s, w, j);
    }
}

/// An access through a tag the check knows, in the check and in the tree.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ce_access6(a: AbsState, dc: XDrv, dk: XDrv, p: TPtr, wr: bool, ck: u8)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
        cE(a, dk),
        cptr_ok(dk, p, ck),
        kaccess(dk.s, ck, wr, true).0 == WATCHED_OK,
        tree_access(a, p, wr) is Ok,
    ensures
        cE(tree_access(a, p, wr)->Ok_0, XDrv { s: kaccess(dk.s, ck, wr, true).1, ..dk }),
        tree_access(a, p, wr)->Ok_0.count == a.count,
{
    hide(kaccess);
    hide(kapply);
    hide(kwrote);
    hide(cctx);
    hide(crel6);
    hide(ce_masks);
    hide(cE);
    lemma_csim_access6(a, dc, dk, p, wr, ck);
    lemma_cctx_get(a, dc);
    lemma_crel6_get(a, dc, dk, 0);
    let q = p->Tag_0;
    let c = dc.tags[q as int];
    assert(ck == c);
    lemma_main_sets(a, q, q);
    let x = eff(a, q);
    assert(a.nodes[x].main);
    let l = local_set(a, x);
    let f = foreign_set(a, x);
    let b = kbelow(c);
    lemma_kaccess_main_branch(dk.s, c, wr);
    let r = kapply(dk.s, b, !b & 63u8, wr);
    assert(r.0 == WATCHED_OK);
    assert(tree_access(a, p, wr) == opt_out(tapply(a, l, f, wr)));
    assert(tapply(a, l, f, wr) is Some);
    assert(ce_masks(dk, l, f, b, !b & 63u8)) by {
        reveal(ce_masks);
        reveal(cE);
        assert forall|j: int|
            2 <= j < 6 && #[trigger] kslot(dk.s, j).chosen && dk.s.cell & kbit(j) == 0u8 implies {
            &&& kind_of(b & kbit(j) != 0u8, (!b & 63u8) & kbit(j) != 0u8) == kof(l, f, dk.hold[j])
            &&& !(b & kbit(j) != 0u8 && (!b & 63u8) & kbit(j) != 0u8)
        } by {
            lemma_ce_glue(a, dc, dk, j);
            lemma_xmasks_main(a, dc, q, j);
        }
    }
    reveal(cE);
    lemma_ce_kapply(a, dk, l, f, b, !b & 63u8, wr);
    let ta = tapply(a, l, f, wr)->Some_0;
    lemma_kwrote_kbook(r.1, r.0 == WATCHED_OK && wr);
    lemma_ce_kbook(ta, XDrv { s: r.1, ..dk }, kwrote(r.1, r.0 == WATCHED_OK && wr));
    assert(XDrv { s: kwrote(r.1, r.0 == WATCHED_OK && wr), ..XDrv { s: r.1, ..dk } } == XDrv {
        s: kaccess(dk.s, ck, wr, true).1,
        ..dk
    });
    lemma_tapply(a, l, f, wr);
}

/// `kexpose` keeps the `cell` bits.
pub proof fn lemma_kexpose_cell(s: KState, c: u8)
    ensures
        kexpose(s, c, true).1.cell == s.cell,
{
}

/// `kexpose` is bookkeeping.
pub proof fn lemma_kexpose_kbook(s: KState, c: u8)
    ensures
        forall|j: int| 2 <= j < 6 ==> kbook(#[trigger] kslot(s, j), kslot(kexpose(s, c, true).1, j)),
        kexpose(s, c, true).1.cell == s.cell,
{
    hide(kslot_of);
    hide(kcell_mark_first);
    hide(kexpose);
    lemma_kexpose_cell(s, c);
    if 0x40u8 <= c && c < 0x80u8 {
        lemma_kexpose_own_slots(s, c, true);
    } else {
        lemma_kexpose_other_slots(s, c, true);
    }
    let s2 = kexpose(s, c, true).1;
    assert(kbook(s.e1, s2.e1) && kbook(s.e2, s2.e2) && kbook(s.e3, s2.e3) && kbook(s.e4, s2.e4));
    assert forall|j: int| 2 <= j < 6 implies kbook(#[trigger] kslot(s, j), kslot(s2, j)) by {}
}

// =============================================================================================
// Protector ends
// =============================================================================================

/// The end of an exposure slot's own reference (slot `i`): the skipped-end bookkeeping, then the
/// unprotect of slot `i`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kend_eown_form(s: KState, c: u8, i: int)
    requires
        !s.lost,
        s.tree_count == 0,
        2 <= i < 6,
        kend_plan(s, c).ends == kbit(i),
    ensures
        kend(s, c).1 == kunprotect(kend_skip(s, c), kbit(i)),
        kend(s, c).0 == WATCHED_OK,
        forall|j: int| 0 <= j < 6 ==> kbook(#[trigger] kslot(s, j), kslot(kend_skip(s, c), j)),
        kend_skip(s, c).cell == s.cell,
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(kskip_slot);
    hide(kend_acc);
    hide(kend_skip);
    hide(kend_plan);
    lemma_kend_eown(s, c, i);
    let p = kend_plan(s, c);
    assert(kbit(i) & 1u8 == 0u8 && kbit(i) & 2u8 == 0u8) by {
        assert(4u8 & 1u8 == 0u8 && 4u8 & 2u8 == 0u8 && 8u8 & 1u8 == 0u8 && 8u8 & 2u8 == 0u8
            && 16u8 & 1u8 == 0u8 && 16u8 & 2u8 == 0u8 && 32u8 & 1u8 == 0u8 && 32u8 & 2u8 == 0u8)
            by (bit_vector);
    }
    assert(!p.is_w && !p.is_t) by {
        reveal(kend_plan);
    }
    lemma_kend_parts(s, c);
    let s1 = kend_skip(s, c);
    lemma_kend_acc_noapply(s, s1, c);
    lemma_kapply_zero(s1);
    assert forall|j: int| 0 <= j < 6 implies kbook(#[trigger] kslot(s, j), kslot(s1, j)) by {
        lemma_kend_skip_j(s, c, j);
        reveal(kskip_slot);
    }
    lemma_kend_skip_j(s, c, 0);
}

/// Slot `i`'s own end in the check, whose tag `t` is that slot's alone, with the tree's unprotect of
/// `t`.
pub proof fn lemma_ce_unprotect_own(b: AbsState, d: XDrv, i: int, t: nat)
    requires
        cE(b, d),
        forall|x: nat| x < b.count ==> #[trigger] b.nodes.dom().contains(x),
        2 <= i < 6,
        kslot(d.s, i).chosen,
        d.hold[i] == t,
        forall|j: int| 2 <= j < 6 && j != i && #[trigger] kslot(d.s, j).chosen ==> d.hold[j] != t,
    ensures
        cE(set_node(b, t, unprotect(b.nodes[t])), XDrv { s: kunprotect(d.s, kbit(i)), ..d }),
{
    let b2 = set_node(b, t, unprotect(b.nodes[t]));
    let s2 = kunprotect(d.s, kbit(i));
    let d2 = XDrv { s: s2, ..d };
    assert(ce_j(b, d, i));
    assert(t < b.count);
    lemma_kunprotect_j(d.s, kbit(i), 0);
    assert forall|j: int| 2 <= j < 6 implies #[trigger] ce_j(b2, d2, j) by {
        assert(ce_j(b, d, j));
        lemma_kunprotect_j(d.s, kbit(i), j);
        let y = kslot(d.s, j);
        let h = d.hold[j];
        if y.chosen {
            assert(b.nodes.dom().contains(h));
            if j == i {
                assert(kbit(i) & kbit(i) != 0u8) by {
                    assert(4u8 & 4u8 != 0u8 && 8u8 & 8u8 != 0u8 && 16u8 & 16u8 != 0u8 && 32u8
                        & 32u8 != 0u8) by (bit_vector);
                }
                assert(b2.nodes[h] == unprotect(b.nodes[t]));
                lemma_ce_unprotect(y, of_node(unprotect(b.nodes[t])));
            } else {
                assert(kbit(i) & kbit(j) == 0u8) by {
                    if kbit(i) & kbit(j) != 0u8 {
                        lemma_kbit_distinct(i, j);
                    }
                }
                assert(unprotect_fn(y, false) == y);
                assert(b2.nodes[h] == b.nodes[h]);
            }
        }
    }
}

/// The end of an exposure slot's own reference (slot `i`, tag `t`), in the check and in the tree.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ce_end_eown6(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
        cE(a, dk),
        2 <= i < 6,
        t < a.count,
        clive(dk, t),
        kslot(dc.s, i).chosen,
        dc.hold[i] == t,
        kslot_of(dc.s, kbelow(dc.tags[t as int])) == kbit(i),
        0x40u8 <= dc.tags[t as int] < 0x80u8,
        kbelow(dc.tags[t as int]) != 0u8,
        tree_end(a, t) is Ok,
    ensures
        cE(tree_end(a, t)->Ok_0, XDrv { s: kend(dk.s, dk.tags[t as int]).1, ..dk }),
{
    hide(kend);
    hide(kunprotect);
    hide(kend_skip);
    hide(cctx);
    hide(crel6);
    hide(cE);
    let c = dc.tags[t as int];
    lemma_crel6_get(a, dc, dk, t);
    lemma_cctx_get(a, dc);
    assert(dk.tags[t as int] == c);
    lemma_kend_plan_same6(a, dc, dk, t, i);
    lemma_kend_eown_form(dk.s, c, i);
    let s1 = kend_skip(dk.s, c);
    let d1 = XDrv { s: s1, ..dk };
    lemma_xstr_get(a, dc);
    // The check's slot `i` is filled with `t`, and no other filled exposure slot holds `t`.
    assert(crel_eslot(dc, dk, i));
    assert(kslot(dk.s, i).chosen && dk.hold[i] == t);
    assert forall|j: int| 2 <= j < 6 && j != i && #[trigger] kslot(dk.s, j).chosen implies dk.hold[j]
        != t by {
        reveal(cE);
        lemma_ce_glue(a, dc, dk, j);
        assert(xinj(dc, i, j));
    }
    assert(forall|j: int| 0 <= j < 6 ==> #[trigger] kslot(s1, j).chosen == kslot(dk.s, j).chosen);
    let n = a.nodes[t];
    lemma_ti_dom(a);
    if end_cond(n) {
        let l = local_set(a, t);
        let f = end_foreign(a, t);
        let w = n.perm == Perm::Active;
        assert(a.nodes[t].main);
        assert(tapply(a, l, f, w) is Some);
        let b = tapply(a, l, f, w)->Some_0;
        reveal(cE);
        lemma_ce_tapply(a, dk, l, f, w);
        lemma_ce_kbook(b, dk, s1);
        lemma_ce_unprotect_own(b, d1, i, t);
        assert(tree_end(a, t)->Ok_0 == set_node(b, t, unprotect(b.nodes[t])));
    } else {
        reveal(cE);
        lemma_ce_kbook(a, dk, s1);
        lemma_ce_unprotect_own(a, d1, i, t);
        assert(tree_end(a, t)->Ok_0 == set_node(a, t, unprotect(a.nodes[t])));
    }
    assert(XDrv { s: kunprotect(s1, kbit(i)), ..d1 } == XDrv { s: kend(dk.s, c).1, ..dk });
}

/// The masks of the end of `W`'s or `T`'s own reference agree, on the filled exposure slots, with
/// the tree's sets of the end access.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_ce_end_masks6(a: AbsState, dc: XDrv, dk: XDrv, pend: u8, t: nat, i: int)
    requires
        cend_pre6(a, dc, dk, t, i),
        cE(a, dk),
        xprel(a, dc, pend),
    ensures
        ({
            let x = kslot(dk.s, i);
            let applies = x.protected && x.initialized && x.valid;
            let mk = cend_masks(dk.s, i);
            &&& applies == end_cond(a.nodes[t])
            &&& applies ==> mk.2 == (a.nodes[t].perm == Perm::Active)
            &&& !applies ==> mk == (0u8, 0u8, false)
            &&& applies ==> ce_masks(dk, local_set(a, t), end_foreign(a, t), mk.0, mk.1)
        }),
{
    hide(crel_slot);
    hide(ksim);
    hide(ce_masks);
    hide(kholders);
    hide(kchosen);
    hide(cE);
    hide(cctx);
    hide(crel6);
    lemma_cend_pre6_get(a, dc, dk, t, i);
    lemma_cctx_get(a, dc);
    lemma_crel6_get(a, dc, dk, 0);
    lemma_xstr_get(a, dc);
    let xc = kslot(dc.s, i);
    let x = kslot(dk.s, i);
    reveal(crel_slot);
    reveal(ksim);
    assert(crel_slot(dc, dk, i));
    assert(x.anc == xc.anc && x.valid == xc.valid && x.protected == xc.protected
        && x.initialized == xc.initialized);
    let applies = x.protected && x.initialized && x.valid;
    // The unrolled run's slot `i` and the node of `t`.
    lemma_xprel_get(a, dc, pend);
    assert(xperm_j(a, dc, pend, i));
    assert(dc.s.cell & kbit(i) == 0u8) by {
        assert(1u8 & 3u8 != 0u8 && 2u8 & 3u8 != 0u8) by (bit_vector);
        let cc = dc.s.cell;
        assert(cc & 3u8 == 0u8 ==> cc & 1u8 == 0u8 && cc & 2u8 == 0u8) by (bit_vector);
    }
    lemma_xsr_end(xc, a.nodes[t], xc.tree == 0, pend & kbit(i) != 0u8);
    if applies {
        assert(x.frozen == xc.frozen);
        if !xc.frozen {
            assert(x.active == xc.active);
        }
        let bi = kbit(i);
        let an = x.anc;
        let dsk = kholders(dk.s, bi) & !bi;
        let dsc = kholders(dc.s, bi) & !bi;
        let fk = kchosen(dk.s) & !an & !dsk;
        assert(kwild_slots(dc.s) == 0u8);
        assert(xslot_ok(a, dc, i));
        assert(xc.tree == 0);
        assert(ce_masks(dk, local_set(a, t), end_foreign(a, t), an, fk)) by {
            reveal(ce_masks);
            assert forall|j: int|
                2 <= j < 6 && #[trigger] kslot(dk.s, j).chosen && dk.s.cell & kbit(j) == 0u8 implies {
                &&& kind_of(an & kbit(j) != 0u8, fk & kbit(j) != 0u8) == kof(local_set(a, t),
                    end_foreign(a, t), dk.hold[j])
                &&& !(an & kbit(j) != 0u8 && fk & kbit(j) != 0u8)
            } by {
                reveal(cE);
                lemma_ce_glue(a, dc, dk, j);
                assert(crel_eslot(dc, dk, j));
                reveal(crel_e);
                lemma_xmasks_end_wt(a, dc, t, i, j);
                lemma_kholders_j(dc.s, bi, j);
                lemma_kholders_j(dk.s, bi, j);
                lemma_kmasks_j(dc.s, j);
                lemma_kmasks_j(dk.s, j);
                let b = kbit(j);
                let cc = kchosen(dc.s);
                let ckk = kchosen(dk.s);
                let hc = kholders(dc.s, bi);
                let hk = kholders(dk.s, bi);
                assert(((cc & !an & !(hc & !bi) & !0u8) & b != 0u8) == (cc & b != 0u8 && an & b
                    == 0u8 && !(hc & b != 0u8 && bi & b == 0u8))) by (bit_vector)
                    requires
                        b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
                ;
                assert(((ckk & !an & !(hk & !bi)) & b != 0u8) == (ckk & b != 0u8 && an & b == 0u8
                    && !(hk & b != 0u8 && bi & b == 0u8))) by (bit_vector)
                    requires
                        b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
                ;
            }
        }
    }
}

/// The end of `W`'s or `T`'s own reference (slot `i`, tag `t`), in the check and in the tree: the
/// check applies the end access exactly when the tree does, with the same masks on the exposure
/// slots.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ce_end_wt6(a: AbsState, dc: XDrv, dk: XDrv, pend: u8, t: nat, i: int)
    requires
        cend_pre6(a, dc, dk, t, i),
        cE(a, dk),
        xprel(a, dc, pend),
        kend(dk.s, dk.tags[t as int]).0 == WATCHED_OK,
        tree_end(a, t) is Ok,
    ensures
        cE(tree_end(a, t)->Ok_0, XDrv { s: kend(dk.s, dk.tags[t as int]).1, ..dk }),
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(unprotect_fn);
    hide(cend_masks);
    hide(cend_pre6);
    hide(ce_masks);
    hide(cE);
    lemma_cend_pre6_get(a, dc, dk, t, i);
    reveal(cend_pre6);
    lemma_cctx_get(a, dc);
    lemma_xstr_get(a, dc);
    let c = dk.tags[t as int];
    lemma_ce_end_masks6(a, dc, dk, pend, t, i);
    let mk = cend_masks(dk.s, i);
    let r = kapply(dk.s, mk.0, mk.1, mk.2);
    lemma_kend_own_j(dk.s, c, i, 0);
    assert(r.0 == WATCHED_OK);
    let s2 = kend(dk.s, c).1;
    // The exposure slots after the end are those after the access, and so are the `cell` bits.
    assert forall|j: int| 2 <= j < 6 implies kbook(#[trigger] kslot(r.1, j), kslot(s2, j)) by {
        lemma_kend_own_j(dk.s, c, i, j);
        assert(kbit(i) & kbit(j) == 0u8) by {
            if kbit(i) & kbit(j) != 0u8 {
                lemma_kbit_distinct(i, j);
            }
        }
        reveal(unprotect_fn);
    }
    lemma_kend_flags(dk.s, c);
    lemma_kapply_j(dk.s, mk.0, mk.1, mk.2, 0);
    // No filled exposure slot of the check holds `t`.
    assert forall|j: int| 2 <= j < 6 && #[trigger] kslot(r.1, j).chosen implies dk.hold[j] != t by {
        lemma_kapply_chosen(dk.s, mk.0, mk.1, mk.2, j);
        reveal(cE);
        lemma_ce_glue(a, dc, dk, j);
        assert(xinj(dc, i, j));
    }
    let n = a.nodes[t];
    let dr = XDrv { s: r.1, ..dk };
    lemma_ti_dom(a);
    if end_cond(n) {
        let l = local_set(a, t);
        let f = end_foreign(a, t);
        assert(a.nodes[t].main);
        assert(tapply(a, l, f, mk.2) is Some);
        let b = tapply(a, l, f, mk.2)->Some_0;
        reveal(cE);
        lemma_ce_kapply(a, dk, l, f, mk.0, mk.1, mk.2);
        lemma_ce_tapply(a, dk, l, f, mk.2);
        lemma_ce_set_other(b, dr, t, unprotect(b.nodes[t]));
        lemma_ce_kbook(set_node(b, t, unprotect(b.nodes[t])), dr, s2);
        assert(tree_end(a, t)->Ok_0 == set_node(b, t, unprotect(b.nodes[t])));
    } else {
        lemma_kapply_zero(dk.s);
        assert(r.1 == dk.s);
        assert(dr == dk);
        reveal(cE);
        lemma_ce_set_other(a, dr, t, unprotect(n));
        lemma_ce_kbook(set_node(a, t, unprotect(n)), dr, s2);
        assert(tree_end(a, t)->Ok_0 == set_node(a, t, unprotect(n)));
    }
    assert(XDrv { s: s2, ..dr } == XDrv { s: kend(dk.s, c).1, ..dk });
}

/// The protector end of `t` in the check and in the tree.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_ce_end6(a: AbsState, dc: XDrv, dk: XDrv, pend: u8, t: nat)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
        cE(a, dk),
        xprel(a, dc, pend),
        cend_r(dk, t).0 == WATCHED_OK,
        tree_end(a, t) is Ok,
    ensures
        cE(tree_end(a, t)->Ok_0, XDrv { s: cend_r(dk, t).1, ..dk }),
{
    hide(kend);
    hide(cctx);
    hide(crel6);
    hide(cend_pre6);
    hide(cE);
    hide(tree_end);
    lemma_crel6_get(a, dc, dk, t);
    lemma_cctx_get(a, dc);
    if t < dc.tags.len() {
        let c = dc.tags[t as int];
        let ck = dk.tags[t as int];
        lemma_ccode_known(a, dc, t);
        lemma_kend_flags(dk.s, ck);
        // No filled exposure slot of the check holds `t`, unless `t` is one's own reference.
        if 0x40u8 <= c < 0x80u8 {
            let i = lemma_kend_own(a, dc, t);
            if clive(dk, t) {
                assert(ck == c);
                if i < 2 {
                    reveal(cend_pre6);
                    assert(cend_pre6(a, dc, dk, t, i));
                    lemma_ce_end_wt6(a, dc, dk, pend, t, i);
                } else {
                    lemma_ce_end_eown6(a, dc, dk, t, i);
                }
            } else {
                assert(ck == WATCHED_UNKNOWN_TAG);
                lemma_kend_unknown_tag(dk.s);
                assert forall|j: int| 2 <= j < 6 && #[trigger] kslot(dk.s, j).chosen implies dk.hold[j]
                    != t by {
                    reveal(cE);
                    lemma_ce_glue(a, dc, dk, j);
                }
                reveal(tree_end);
                lemma_ce_tree_step(a, dk, TEv::EndProt(t));
                assert(XDrv { s: dk.s, ..dk } == dk);
            }
        } else {
            lemma_xstr_get(a, dc);
            assert forall|j: int| 2 <= j < 6 && #[trigger] kslot(dk.s, j).chosen implies dk.hold[j]
                != t by {
                reveal(cE);
                lemma_ce_glue(a, dc, dk, j);
                assert(xslot_ok(a, dc, j));
                if dk.hold[j] == t {
                    let an = kslot(dc.s, j).anc;
                    assert(an < 64 ==> 0x40u8 <= (0x40u8 | an) && (0x40u8 | an) < 0x80u8)
                        by (bit_vector);
                }
            }
            reveal(tree_end);
            lemma_ce_tree_step(a, dk, TEv::EndProt(t));
            let b = tree_end(a, t)->Ok_0;
            if clive(dk, t) {
                assert(ck == c);
                lemma_noown_plan(dk.s, c);
                assert forall|j: int| 2 <= j < 6 implies kbook(#[trigger] kslot(dk.s, j), kslot(
                    kend(dk.s, c).1, j)) by {
                    lemma_kend_noown_book(dk.s, c, j);
                }
                lemma_ce_kbook(b, dk, kend(dk.s, c).1);
            } else {
                assert(ck == WATCHED_UNKNOWN_TAG);
                lemma_kend_unknown_tag(dk.s);
                assert(XDrv { s: dk.s, ..dk } == dk);
            }
        }
    } else {
        assert(cend_r(dk, t) == (WATCHED_OK, dk.s));
        assert(XDrv { s: dk.s, ..dk } == dk);
        reveal(tree_end);
        assert(tree_end(a, t) == Out::Ok(a));
    }
}

// =============================================================================================
// Deallocations, exposures, retags, and every event
// =============================================================================================

/// A deallocation in the check and in the tree.
pub proof fn lemma_ce_dealloc6(a: AbsState, dc: XDrv, dk: XDrv, p: TPtr, ck: u8)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
        cE(a, dk),
        cptr_ok(dk, p, ck),
        kdealloc(dk.s, ck, true).0 == WATCHED_OK,
        tree_dealloc(a, p) is Ok,
    ensures
        cE(tree_dealloc(a, p)->Ok_0, XDrv { s: kdealloc(dk.s, ck, true).1, ..dk }),
{
    hide(kaccess);
    hide(cctx);
    hide(crel6);
    hide(cE);
    hide(tree_access);
    let r = kaccess(dk.s, ck, true, true);
    assert(r.0 == WATCHED_OK);
    assert(kdealloc(dk.s, ck, true).1 == r.1);
    assert(tree_access(a, p, true) is Ok);
    assert(tree_dealloc(a, p)->Ok_0 == tree_access(a, p, true)->Ok_0);
    lemma_ce_access6(a, dc, dk, p, true, ck);
}

/// An exposure in the check and in the tree: it changes no permission.
pub proof fn lemma_ce_expose6(a: AbsState, dk: XDrv, p: TPtr, c: u8)
    requires
        cE(a, dk),
        ti(a),
        !(p is Int),
        tree_expose(a, p) is Ok,
    ensures
        cE(tree_expose(a, p)->Ok_0, XDrv { s: kexpose(dk.s, c, true).1, ..dk }),
{
    hide(kexpose);
    hide(cE);
    lemma_kexpose_kbook(dk.s, c);
    lemma_ce_kbook(a, dk, kexpose(dk.s, c, true).1);
    let d2 = XDrv { s: kexpose(dk.s, c, true).1, ..dk };
    match p {
        TPtr::Tag(e) => {
            if e < a.count {
                lemma_ce_set_exposed(a, d2, e);
            } else {
                lemma_ce_same_nodes(a, tree_expose(a, p)->Ok_0, d2);
            }
        },
        TPtr::Int => {},
        TPtr::Unknown => {
            lemma_ce_same_nodes(a, tree_expose(a, p)->Ok_0, d2);
        },
    }
}

/// An exposure the check cannot see (of a pointer whose tag it does not know), at an event the
/// tree does not change.
pub proof fn lemma_ce_expose_unknown(a: AbsState, dk: XDrv)
    requires
        cE(a, dk),
    ensures
        cE(a, XDrv { s: kexpose(dk.s, WATCHED_UNKNOWN_TAG, true).1, ..dk }),
{
    hide(kexpose);
    lemma_kexpose_kbook(dk.s, WATCHED_UNKNOWN_TAG);
    lemma_ce_kbook(a, dk, kexpose(dk.s, WATCHED_UNKNOWN_TAG, true).1);
}

/// Slot `j` and its `cell` bit after a retag of the check from the state `s1` after its read.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnb_slot6(s1: KState, ck: u8, g: Retag, chn: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        ({
            let pl = cnb_plan(s1, ck, g, chn);
            let s2 = cnb_state(s1, ck, g, chn);
            let c = pl.is_cell;
            &&& kslot(s2, j) == fill_fn(kslot(s1, j), kpick(pl, j), pl.anc, pl.tree, g.covers
                && !c, pl.interior, g.is_shared && !c, g.is_protected && !c, g.is_strong,
                s1.any_write)
            &&& (s2.cell & kbit(j) != 0u8) == (if kpick(pl, j) {
                c
            } else {
                s1.cell & kbit(j) != 0u8
            })
            &&& kpick(pl, j) ==> pl.fresh && !pl.unknown
            &&& pl.interior ==> !(g.is_shared && !c)
            &&& c == new_is_cell(g)
        }),
{
    let pl = cnb_plan(s1, ck, g, chn);
    let s2 = cnb_state(s1, ck, g, chn);
    let c = pl.is_cell;
    lemma_m6_kbit(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4, j);
    let pk = pl.picked;
    let cm: u8 = if c { 0xFFu8 } else { 0u8 };
    let c0 = s1.cell;
    assert(s2.cell == (pk & cm) | (!pk & c0));
    let b = kbit(j);
    assert((pk & b != 0u8) == kpick(pl, j));
    assert((((pk & cm) | (!pk & c0)) & b != 0u8) == (if pk & b != 0u8 {
        cm & b != 0u8
    } else {
        c0 & b != 0u8
    })) by (bit_vector)
        requires
            b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
    ;
    assert((cm & b != 0u8) == c) by {
        assert(0xFFu8 & b != 0u8 && 0u8 & b == 0u8) by (bit_vector)
            requires
                b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
        ;
    }
}

/// A retag in the check and in the tree. A slot the check fills holds the new tag, as its node
/// is.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_ce_retag6(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv)
    requires
        cev_pre6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
        cE(a, dk),
        ev is Retag,
        tree_step(a, ev) is Ok,
    ensures
        cE(tree_step(a, ev)->Ok_0, dk2),
{
    hide(kaccess);
    hide(crel6);
    hide(cctx);
    hide(cnew);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(tree_access);
    hide(cE);
    hide(cev_pre6);
    hide(xstep);
    hide(cstep);
    let p = ev->Retag_0;
    let g = ev->Retag_1;
    assert(cctx(a, dc) && crel6(a, dc, dk) && no_int_ev(ev) && cstep(chk, dk, ev, rs, codek, dk2)
        && codek == WATCHED_OK) by {
        reveal(cev_pre6);
    }
    let n = dk.tags.len() as nat;
    lemma_crel6_get(a, dc, dk, 0);
    lemma_cctx_get(a, dc);
    reveal(cstep);
    lemma_cstep_retag(chk, dk, p, g, rs, codek, dk2);
    let ck = cptag(dk, p, rs);
    let rk = cread(dk.s, ck, g);
    let rd = g.covers && !new_is_cell(g);
    assert(!(p is Int));
    assert(ck == xtag(dk, p) || ck == WATCHED_UNKNOWN_TAG);
    let b = if rd {
        tree_access(a, p, false)->Ok_0
    } else {
        a
    };
    lemma_cread_tree(a, b, p, g);
    let d1 = XDrv { s: rk.1, ..dk };
    if rd {
        assert(rk == kaccess(dk.s, ck, false, true));
        assert(tree_access(a, p, false) is Ok);
        lemma_ce_access6(a, dc, dk, p, false, ck);
    } else {
        assert(rk == (WATCHED_OK, dk.s));
        assert(d1 == dk);
    }
    assert(cE(b, d1));
    let chn = chk(n);
    let pl = cnb_plan(rk.1, ck, g, chn);
    lemma_cnew_parts(chn, dk, ck, p, g, rk.1);
    assert(dk2 == cnew(chn, dk, ck, p, g, rk.1));
    let t2 = tree_new_tag(b, p, g);
    assert(tree_step(a, ev)->Ok_0 == t2);
    assert(b.count == n);
    assert forall|j: int| 2 <= j < 6 implies #[trigger] ce_j(t2, dk2, j) by {
        reveal(cE);
        assert(ce_j(b, d1, j));
        lemma_cnb_slot6(rk.1, ck, g, chn, j);
        let c = pl.is_cell;
        let y1 = kslot(rk.1, j);
        if kpick(pl, j) {
            // A fresh tag: the parent is a tag the check knows, and the tree adds its node.
            assert(ck != WATCHED_UNKNOWN_TAG) by {
                reveal(knb_plan);
            }
            assert(p is Tag && p->Tag_0 < n);
            let q = p->Tag_0;
            let m = new_node(b, Some(q), b.count, g);
            assert(t2 == add_node(b, m));
            assert(dk2.hold[j] == n);
            assert(t2.nodes[n] == m);
            assert(m.cell == c && m.protected == (g.is_protected && !c));
            lemma_ce_fill(y1, pl.anc, pl.tree, g.covers && !c, pl.interior, g.is_shared && !c,
                g.is_protected && !c, g.is_strong, rk.1.any_write, of_node(m));
        } else {
            lemma_slot_nofill(y1, pl.anc, pl.tree, g.covers && !c, pl.interior, g.is_shared
                && !c, g.is_protected && !c, g.is_strong, rk.1.any_write);
            assert(kslot(dk2.s, j) == y1);
            assert(dk2.hold[j] == dk.hold[j]);
            if y1.chosen {
                let h = dk.hold[j];
                lemma_ti_wn(b, h);
                match p {
                    TPtr::Tag(q) => {
                        if q < b.count {
                            assert(t2.nodes[h] == b.nodes[h]);
                        }
                    },
                    _ => {},
                }
                assert(t2.nodes[h] == b.nodes[h]);
            }
        }
    }
    reveal(cE);
}

/// One event of the check, related to the unrolled run's (`cev_pre6`), which the tree accepts:
/// the check's exposure slots keep `ce_j`. The unrolled run's permission relation (`xprel`)
/// gives the end access of `W`'s and `T`'s own references.
pub proof fn lemma_ce_step6(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv, pend: u8)
    requires
        cev_pre6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
        cE(a, dk),
        xprel(a, dc, pend),
        tree_step(a, ev) is Ok,
    ensures
        cE(tree_step(a, ev)->Ok_0, dk2),
{
    hide(cev_pre6);
    hide(cE);
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    hide(crel6);
    hide(cctx);
    if ev is Retag {
        lemma_ce_retag6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2);
    } else {
        assert(cctx(a, dc) && crel6(a, dc, dk) && no_int_ev(ev) && cstep(chk, dk, ev, rs, codek,
            dk2) && codek == WATCHED_OK) by {
            reveal(cev_pre6);
        }
        lemma_cctx_get(a, dc);
        lemma_cstep_plain(chk, dk, ev, rs, codek, dk2);
        match ev {
            TEv::Access(p, wr) => {
                lemma_ce_access6(a, dc, dk, p, wr, cptag(dk, p, rs));
            },
            TEv::Dealloc(p) => {
                lemma_ce_dealloc6(a, dc, dk, p, cptag(dk, p, rs));
            },
            TEv::Expose(p) => {
                lemma_ce_expose6(a, dk, p, cptag(dk, p, rs));
            },
            TEv::EndProt(t) => {
                lemma_ce_end6(a, dc, dk, pend, t);
            },
            TEv::Retag(_, _) => {},
        }
    }
}

/// One step of the check, related to the unrolled run's by `crel6` after it (whose state after it
/// has the encoding's invariants), keeps `ckhc` when its exposure slots keep `cE`: `W` and `T` as
/// without exposure slots, the exposure slots by `cE`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_ckhc_step6(chk: spec_fn(nat) -> u8, a2: AbsState, dc2: XDrv, d: XDrv, ev: TEv,
    rs: bool, code: u8, d2: XDrv)
    requires
        ckhc(d),
        cstep(chk, d, ev, rs, code, d2),
        crel6(a2, dc2, d2),
        kall_raw_ok(dc2.s),
        cE(a2, d2),
    ensures
        ckhc(d2),
{
    hide(khwd);
    hide(khw);
    hide(khc);
    hide(cstep);
    hide(crel_v);
    hide(ksim);
    hide(kraw_ok);
    hide(cE);
    hide(crel6);
    lemma_cstep_moves(chk, d, ev, rs, code, d2);
    lemma_crel6_get(a2, dc2, d2, 0);
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(d2.s, j).chosen implies khc(kslot(d2.s,
        j)) by {
        let y = kslot(d.s, j);
        let y2 = kslot(d2.s, j);
        let x2 = kslot(dc2.s, j);
        reveal(khwd);
        assert(khwj(d.s, d2.s, j));
        assert(kraw2(y2));
        if j < 2 {
            assert(crel_slot(dc2, d2, j));
            reveal(crel_v);
            assert(x2.chosen && ksim(x2, y2));
            reveal(kraw_ok);
            assert(slot_ok(x2));
            lemma_khc_next(y, y2, x2);
        } else {
            reveal(cE);
            lemma_ce_khc(a2, d2, j);
        }
    }
}

// =============================================================================================
// The head of a loop whose snapshot is a state of the check, with exposure slots
// =============================================================================================

/// The check's start at the head `dh` (the unrolled run's state there) of a loop whose snapshot
/// `de` is a state of the check, with exposure slots: the head state from `de.s`, with `dh.s`'s
/// choices for `W` and `T` and the snapshot's for the exposure slots (`kmix`); the check's codes
/// for the tags older than the loop (`nb` tags at its entry), the others unknown.
pub open spec fn chead_g6(de: XDrv, dh: XDrv, nb: nat, common: u8, writers: u8, may: u8, inits: u8) -> XDrv {
    chead_g(de, XDrv { s: kmix(de.s, dh.s), ..dh }, nb, common, writers, may, inits)
}

/// The unrolled run's exposure slots at the head `l` are those at the entry `b`: filled alike,
/// with the same tags, ancestors and exposure.
pub open spec fn cestill(tr: Seq<XDrv>, b: nat, l: nat) -> bool {
    forall|j: int|
        2 <= j < 6 ==> ekeep(#[trigger] kslot(tr[b as int].s, j), kslot(tr[l as int].s, j)) && (
        kslot(tr[b as int].s, j).chosen ==> tr[l as int].hold[j] == tr[b as int].hold[j])
}

/// A slot whose choices are its own: the head keeps it and passes its check, given the head's
/// consistency.
pub proof fn lemma_khead_self(x: WatchedSlot, common: bool, writers: bool, may: bool, init_ok: bool)
    requires
        kraw2(x),
        x.chosen ==> khc(x),
    ensures
        khead_slot(x, common, writers, may, init_ok, x.valid, x.valid && x.active, x.valid && x.frozen,
            x.valid && x.conflicted, x.initialized) == x,
        khead_ok(x, x),
{
}

/// The same exposure slots, tags and `cell` bits keep `cE`.
pub proof fn lemma_ce_same_e(a: AbsState, d: XDrv, d2: XDrv)
    requires
        cE(a, d),
        forall|j: int| 2 <= j < 6 ==> #[trigger] kslot(d2.s, j) == kslot(d.s, j),
        forall|j: int| 2 <= j < 6 && #[trigger] kslot(d.s, j).chosen ==> d2.hold[j] == d.hold[j],
        d2.s.cell == d.s.cell,
    ensures
        cE(a, d2),
{
    assert forall|j: int| 2 <= j < 6 implies #[trigger] ce_j(a, d2, j) by {
        assert(ce_j(a, d, j));
        assert(kslot(d2.s, j) == kslot(d.s, j));
    }
}

/// Slot `j` of the head state from a snapshot `e2` of the check, with the choices of `kmix(e2,
/// x)`: theorem 24 for `W` and `T`, the snapshot's own slot for an exposure slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cover_mix_j(e: KState, e2: KState, x: KState, common: u8, writers: u8,
    may: u8, inits: u8, j: int)
    requires
        0 <= j < 6,
        j < 2 ==> khrel_j(e, e2, kmix(e2, x), j),
        kraw2(kslot(e2, j)),
        kslot(e2, j).chosen ==> khc(kslot(e2, j)),
        klatch(kmix(e2, x), e2, common, writers, may, inits),
    ensures
        ({
            let h = khv(e2, kmix(e2, x), common, writers, may, inits);
            &&& khead_ok(kslot(e2, j), kslot(h, j))
            &&& j < 2 && kslot(e2, j).chosen ==> ksim(kslot(x, j), kslot(h, j)) && khc(kslot(h,
                j))
            &&& !(j < 2 && kslot(e2, j).chosen) ==> kslot(h, j) == kslot(e2, j)
        }),
{
    hide(khead_slot);
    hide(khead_ok);
    hide(khv);
    hide(klatch);
    hide(khrel_j);
    hide(ksim);
    hide(khc);
    let xm = kmix(e2, x);
    if j < 2 {
        lemma_cover_rel_j(e, e2, xm, common, writers, may, inits, j);
        assert(kslot(xm, j) == kslot(x, j));
    } else {
        lemma_khv_j(e2, xm, common, writers, may, inits, j);
        let ej = kslot(e2, j);
        assert(kslot(xm, j) == ej);
        lemma_khead_self(ej, common & kbit(j) != 0, writers & kbit(j) != 0, may & kbit(j) != 0, inits & kbit(j) != 0);
    }
}

/// The head of a loop whose snapshot `de` is a state of the check related to the unrolled run at
/// the entry `b`, with exposure slots: at a head `l` where the latch check of `W` and `T` of the
/// unrolled run's state against `de` passes, with L2 and L4, where no slot dead at the entry came
/// back (`cnorevive`), and where the unrolled run's exposure slots are those at the entry
/// (`cestill`), the head state passes the head's check, is related to the unrolled run at `l`,
/// keeps `ckhc`, and its exposure slots, the snapshot's, keep `cE` through the iterations
/// before `l`.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_chead_rel6(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, b: nat, l: nat, de: XDrv, common: u8, writers: u8, may: u8, inits: u8)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        a5_frames(evs),
        b <= l <= evs.len(),
        tree_ok(evs.take(l as int)),
        forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK,
        cl2(evs, b, l),
        cl4(evs, b, l),
        crel6(tree_run(evs.take(b as int))->Ok_0, tr[b as int], de),
        ckhc(de),
        cE(tree_run(evs.take(b as int))->Ok_0, de),
        klatch(kmix(de.s, tr[l as int].s), de.s, common, writers, may, inits),
        cnorevive(tr, de, b, l),
        cestill(tr, b, l),
    ensures
        ({
            let dk = chead_g6(de, tr[l as int], tr[b as int].tags.len() as nat, common, writers,
                may, inits);
            &&& khead_result(de.s, dk.s)
            &&& crel6(tree_run(evs.take(l as int))->Ok_0, tr[l as int], dk)
            &&& ckhc(dk)
            &&& cE(tree_run(evs.take(l as int))->Ok_0, dk)
        }),
{
    hide(khv);
    hide(ksim);
    hide(crel_v);
    hide(crel_e);
    hide(cctx);
    hide(khead_result);
    hide(klatch);
    hide(kmono2);
    hide(kraw_ok);
    hide(khc);
    hide(khrel_j);
    hide(khead_ok);
    hide(cE);
    hide(crel6);
    hide(ckhc);
    let nb = tr[b as int].tags.len() as nat;
    let dc = tr[l as int];
    let dk = chead_g6(de, dc, nb, common, writers, may, inits);
    let e = tr[b as int].s;
    let x = dc.s;
    let xm = kmix(de.s, x);
    let hs = dk.s;
    let ab = tree_run(evs.take(b as int))->Ok_0;
    let a = tree_run(evs.take(l as int))->Ok_0;
    assert(hs == khv(de.s, xm, common, writers, may, inits));
    lemma_tree_take_ok(evs, b as int, l as int);
    lemma_chead_rel_run(ch, evs, tr, codes, b, l);
    lemma_cctx_run(ch, evs, tr, codes, l);
    lemma_cctx_get(a, dc);
    lemma_cctx_run(ch, evs, tr, codes, b);
    lemma_cctx_get(ab, tr[b as int]);
    lemma_canc_run(evs, b as int, l as int);
    lemma_nolost_run(ch, evs, tr, codes, l);
    lemma_kconst_run(ch, evs, tr, codes, b);
    lemma_kconst_run(ch, evs, tr, codes, l);
    lemma_crel6_get(ab, tr[b as int], de, 0);
    assert(ckhc(de) ==> kall_raw2(de.s) && forall|j: int| 0 <= j < 6 && #[trigger] kslot(de.s,
        j).chosen ==> khc(kslot(de.s, j))) by {
        reveal(ckhc);
    }
    lemma_chead_hold6(ch, evs, tr, codes, b, l, 0);
    assert(nb == ab.count);
    // The head: theorem 24 for `W` and `T`, the snapshot's slots for the exposure slots.
    assert forall|j: int| 0 <= j < 6 implies khead_ok(#[trigger] kslot(de.s, j), kslot(hs, j)) && (j
        < 2 && kslot(de.s, j).chosen ==> ksim(kslot(x, j), kslot(hs, j)) && khc(kslot(hs, j))) && (
    !(j < 2 && kslot(de.s, j).chosen) ==> kslot(hs, j) == kslot(de.s, j)) by {
        let yj = kslot(de.s, j);
        assert(kraw2(yj)) by {
            assert(kraw2(kslot(de.s, 0)) && kraw2(kslot(de.s, 1)) && kraw2(kslot(de.s, 2)));
            assert(kraw2(kslot(de.s, 3)) && kraw2(kslot(de.s, 4)) && kraw2(kslot(de.s, 5)));
        }
        if j < 2 {
            assert(khrel_j(e, de.s, xm, j)) by {
                reveal(khrel_j);
                if yj.chosen {
                    reveal(crel_v);
                    assert(crel_slot(tr[b as int], de, j));
                    lemma_kraw_ok_j(e, j);
                    lemma_kraw_ok_j(x, j);
                    assert(kslot(xm, j) == kslot(x, j));
                }
            }
        }
        lemma_cover_mix_j(e, de.s, x, common, writers, may, inits, j);
    }
    lemma_khead_result_of(de.s, hs);
    lemma_khv_flags(de.s, xm, common, writers, may, inits);
    // The tags.
    assert(dk.tags.len() == dc.tags.len());
    assert forall|q: int| 0 <= q < dk.tags.len() implies #[trigger] dk.tags[q] == dc.tags[q]
        || dk.tags[q] == WATCHED_UNKNOWN_TAG by {
        if q < nb {
            lemma_xtags_run(ch, evs, tr, codes, b, l, q as nat);
            lemma_crel6_get(ab, tr[b as int], de, q as nat);
            assert(de.tags[q] == tr[b as int].tags[q] || de.tags[q] == WATCHED_UNKNOWN_TAG);
        }
    }
    assert forall|q: nat, u: nat|
        q < a.count && clive(dk, q) && #[trigger] a.nodes[q].ancestors.contains(u) implies clive(
        dk, u) by {
        assert(q < nb);
        assert(clive(de, q));
        assert(q < ab.count);
        assert(a.nodes[q].ancestors == ab.nodes[q].ancestors);
        assert(ab.nodes[q].ancestors.contains(u));
        reveal(crel6);
        assert(clive(de, u));
    }
    // `W` and `T`.
    assert forall|j: int| 0 <= j < 2 implies #[trigger] crel_slot(dc, dk, j) by {
        lemma_chead_hold6(ch, evs, tr, codes, b, l, j);
        lemma_xhold_run6(ch, evs, tr, codes, b, l, j);
        let ej = kslot(e, j);
        let xj = kslot(x, j);
        let yj = kslot(hs, j);
        let dj = kslot(de.s, j);
        let h = dc.hold[j];
        let live = clive(dk, h);
        assert(crel_slot(tr[b as int], de, j));
        reveal(crel_v);
        if dj.chosen {
            assert(ej.chosen && clive(de, tr[b as int].hold[j]));
            assert(h == tr[b as int].hold[j]);
            assert(live);
            assert(ksim(xj, yj));
            reveal(ksim);
            assert(yj.chosen);
            assert(dk.hold[j] == h);
        } else {
            assert(yj == dj);
            assert(!yj.chosen);
            if xj.chosen {
                if ej.chosen {
                    assert(!clive(de, tr[b as int].hold[j]));
                    assert(!live);
                } else {
                    assert(nb <= h);
                    assert(!live);
                }
            }
        }
    }
    // The exposure slots: the snapshot's, holding the unrolled run's tags at the entry.
    assert forall|j: int| 2 <= j < 6 implies #[trigger] crel_eslot(dc, dk, j) by {
        assert(crel_eslot(tr[b as int], de, j));
        reveal(crel_e);
        let ej = kslot(e, j);
        let xj = kslot(x, j);
        let yj = kslot(hs, j);
        assert(yj == kslot(de.s, j));
        assert(ekeep(ej, xj));
        if xj.chosen {
            let h = dc.hold[j];
            assert(h == tr[b as int].hold[j]);
            assert(clive(de, h));
            assert(h < nb);
            assert(clive(dk, h));
        }
    }
    assert(crel_slot(dc, dk, 0) && crel_slot(dc, dk, 1));
    assert(hs.tree_count == 0 && !hs.lost);
    assert(hs.expose_slots == dc.s.expose_slots);
    assert(hs.exposed_values == dc.s.exposed_values);
    assert(hs.cell & 3u8 == 0u8);
    assert(crel6(a, dc, dk)) by {
        reveal(crel6);
    }
    // The head's consistency of the head state.
    assert(ckhc(dk)) by {
        reveal(ckhc);
        assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(hs, j).chosen implies khc(kslot(hs,
            j)) by {
            let dj = kslot(de.s, j);
        }
        assert forall|j: int| 0 <= j < 6 implies kraw2(#[trigger] kslot(hs, j)) by {
            reveal(khc);
            let dj = kslot(de.s, j);
            lemma_khv_j(de.s, xm, common, writers, may, inits, j);
            assert(kraw2(kslot(de.s, j))) by {
                assert(kraw2(kslot(de.s, 0)) && kraw2(kslot(de.s, 1)) && kraw2(kslot(de.s, 2)));
                assert(kraw2(kslot(de.s, 3)) && kraw2(kslot(de.s, 4)) && kraw2(kslot(de.s, 5)));
            }
        }
        assert(kraw2(kslot(hs, 0)) && kraw2(kslot(hs, 1)) && kraw2(kslot(hs, 2)));
        assert(kraw2(kslot(hs, 3)) && kraw2(kslot(hs, 4)) && kraw2(kslot(hs, 5)));
    }
    // The exposure slots keep `cE` through the iterations before the head.
    lemma_ce_tree_run(evs, b as int, l as int, de);
    assert forall|j: int| 2 <= j < 6 && #[trigger] kslot(de.s, j).chosen implies dk.hold[j]
        == de.hold[j] by {
        let ej = kslot(e, j);
        assert(crel_eslot(tr[b as int], de, j));
        reveal(crel_e);
    }
    lemma_ce_same_e(a, de, dk);
}

/// One event of the check related to the unrolled run's, which the tree accepts: the relation,
/// `cE` and `ckhc` hold after it.
pub proof fn lemma_cstep_all6(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv, pend: u8)
    requires
        cev_pre6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
        cE(a, dk),
        ckhc(dk),
        xprel(a, dc, pend),
        tree_step(a, ev) is Ok,
        kall_raw_ok(dc2.s),
    ensures
        codec == WATCHED_OK,
        crel6(tree_step(a, ev)->Ok_0, dc2, dk2),
        cE(tree_step(a, ev)->Ok_0, dk2),
        ckhc(dk2),
        dk.tags.len() <= dk2.tags.len(),
        forall|q: int| 0 <= q < dk.tags.len() ==> #[trigger] dk2.tags[q] == dk.tags[q],
{
    hide(cE);
    hide(crel6);
    hide(ckhc);
    lemma_csim_step6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2);
    lemma_ce_step6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2, pend);
    assert(cstep(chk, dk, ev, rs, codek, dk2));
    lemma_ckhc_step6(chk, tree_step(a, ev)->Ok_0, dc2, dk, ev, rs, codek, dk2);
}

} // verus!
