// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Part E: the `k`-slot monitor (`watched_kspec.rs`, with
//! the wildcard-read rule) against the tree semantics, in runs with pointers created from integers.
//!
//! Phase 1, the structure (`theorem_kstruct`): on every prefix of a run that the tree accepts,
//! for any choices of the slots, each filled slot holds a tag of the tree (`hold`), and
//! - bit `i` of slot `j`'s `anc` is set exactly when slot `i`'s tag is an ancestor of slot `j`'s
//!   (a tag is its own ancestor);
//! - slot `j`'s `tree` is 0 exactly when its tag is in the allocation's tree, and otherwise names
//!   the wildcard tree of its tag, whose root (`roots`) is a tag of the tree;
//! - bit `j` of `tree_older[i]` is set exactly when slot `j`'s tag is older than tree `i`'s root;
//! - a slot is exposed exactly when its tag is, `root_exposed` exactly when the root is, and every
//!   other exposed tag is a slot's, or `many_exposed` or `unknown_exposed` is set;
//! - the code's tag of every tag of the tree follows the code's tag layout: its `below` is
//!   the set of slots above it, its tree is its tree, a slot's own reference or `Cell` mark names
//!   the slot's tag, and the unknown tag stands only for tags of wildcard trees below no slot.
//!
//! The code's run is `xtrace`: `kistep` of Part C with pointers created from integers, the code's
//! tag recorded for every tag the tree creates (the unknown tag where the code lost it), and
//! `exposed_values` set from the start (Kani's `note_exposed` comes before the first pointer
//! created from an integer, and nothing else reads it).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, cand_fn, unprotect_fn, slot_empty_fn, WATCHED_OK,
    WATCHED_ROOT_TAG, WATCHED_UNKNOWN_TAG, WATCHED_EXPOSED_TAG, WATCHED_OTHER_TAG,
    WATCHED_MAX_TREES, WATCHED_NOT_EXPOSED, WATCHED_UNKNOWN_WILDCARD, WATCHED_UNKNOWN_MANY_EXPOSED,
    WATCHED_UNKNOWN,
};
use crate::watched_compose::{lemma_slot_keep, lemma_slot_nofill, lemma_slot_fill, g_interior};
use crate::watched_kspec::*;
use crate::watched_kcompose::{lemma_m6_bit6, kpick, lemma_kslot_of_has, lemma_kapply_shape};
use crate::watched_kperm::lemma_kbit_pair;
use crate::watched_wild::*;

verus! {

// =============================================================================================
// The run of the code next to the tree's
// =============================================================================================

/// The code's state, the code's tag of each tag of the tree (in creation order), and two ghost
/// records: the tag of the tree each slot holds, and the root of each wildcard tree.
pub struct XDrv {
    pub s: KState,
    pub tags: Seq<u8>,
    pub hold: Seq<nat>,
    pub roots: Seq<nat>,
}

/// The tag the instrumentation passes for a pointer of an event.
pub open spec fn xtag(d: XDrv, p: TPtr) -> u8 {
    match p {
        TPtr::Tag(e) => if e < d.tags.len() {
            d.tags[e as int]
        } else {
            WATCHED_UNKNOWN_TAG
        },
        TPtr::Int => WATCHED_EXPOSED_TAG,
        TPtr::Unknown => WATCHED_UNKNOWN_TAG,
    }
}

/// The tree creates a tag for this retag (`tree_new_tag`).
pub open spec fn xadds(d: XDrv, p: TPtr, g: Retag) -> bool {
    match p {
        TPtr::Tag(q) => q < d.tags.len(),
        TPtr::Int => !new_is_cell(g),
        TPtr::Unknown => false,
    }
}

/// After a retag (`d.s` the state after its read, `s` the new state): the code's tag of the new
/// tag, the slot it fills, the wildcard tree it creates.
pub open spec fn xnew(ch: u8, d: XDrv, p: TPtr, g: Retag, s: KState) -> XDrv {
    let tag = xtag(d, p);
    let pl = knb_plan(d.s, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch, true);
    let n = d.tags.len() as nat;
    XDrv {
        s,
        tags: if xadds(d, p, g) {
            d.tags.push(
                knb_tag(d.s, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
                    ch, true),
            )
        } else {
            d.tags
        },
        hold: Seq::new(6, |j: int| if kpick(pl, j) { n } else { d.hold[j] }),
        roots: if pl.grow {
            d.roots.update((d.s.tree_count + 1) as int, n)
        } else {
            d.roots
        },
    }
}

/// One event of the code's run (`kistep` of Part C, with the tags of `xnew`).
pub open spec fn xstep(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv, code: u8, d2: XDrv) -> bool {
    match ev {
        TEv::Access(p, wr) => {
            let r = kaccess(d.s, xtag(d, p), wr, true);
            code == r.0 && d2 == XDrv { s: r.1, ..d }
        },
        TEv::Retag(p, g) => {
            let tag = xtag(d, p);
            let rd = if g.covers && !new_is_cell(g) {
                kaccess(d.s, tag, false, true)
            } else {
                (WATCHED_OK, d.s)
            };
            let n = d.tags.len() as nat;
            &&& code == rd.0
            &&& d2 == xnew(ch(n), XDrv { s: rd.1, ..d }, p, g, knb_state(rd.1, tag, true,
                g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, g.is_strong, ch(n),
                true))
        },
        TEv::EndProt(t) => if t < d.tags.len() {
            let r = kend(d.s, d.tags[t as int]);
            code == r.0 && d2 == XDrv { s: r.1, ..d }
        } else {
            code == WATCHED_OK && d2 == d
        },
        TEv::Dealloc(p) => {
            let r = kdealloc(d.s, xtag(d, p), true);
            code == r.0 && d2 == XDrv { s: r.1, ..d }
        },
        TEv::Expose(p) => {
            let r = kexpose(d.s, xtag(d, p), true);
            r.0 && code == WATCHED_OK && d2 == XDrv { s: r.1, ..d }
        },
    }
}

/// Once a protected reference no slot can watch was created (`lost`), every access and
/// protector end fails closed and changes nothing.
pub proof fn lemma_klost(s: KState)
    ensures
        forall|tag: u8, wr: bool, mw: bool| s.lost ==> #[trigger] kaccess(s, tag, wr, mw) == (
            WATCHED_UNKNOWN, s),
        forall|tag: u8| s.lost ==> #[trigger] kend(s, tag) == (WATCHED_UNKNOWN, s),
        forall|tag: u8, mw: bool| s.lost ==> #[trigger] kdealloc(s, tag, mw) == (WATCHED_UNKNOWN,
            s),
{
}

/// The start: `watched_initialize`, then `note_exposed` (or not), and the root's tag.
pub open spec fn xinit(d: XDrv) -> bool {
    &&& kinit(KState { exposed_values: false, ..d.s }, d.s.tracked_object_id, d.s.tracked_offset,
        d.s.expose_slots)
    &&& d.tags == seq![WATCHED_ROOT_TAG]
    &&& d.hold.len() == 6
    &&& d.roots.len() == 14
}

/// A run of the code on the events `evs` with the choices `ch`.
pub open spec fn xtrace(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>)
    -> bool {
    &&& tr.len() == evs.len() + 1
    &&& codes.len() == evs.len()
    &&& xinit(tr[0])
    &&& forall|k: int| 0 <= k < evs.len() ==> #[trigger] xstep(ch, tr[k], evs[k], codes[k], tr[k + 1])
}

// =============================================================================================
// The relation
// =============================================================================================

/// Slot `j` holds tag `x`.
pub open spec fn xheld(d: XDrv, j: int, x: nat) -> bool {
    kslot(d.s, j).chosen && d.hold[j] == x
}

/// Some slot holds `x`.
pub open spec fn xany(d: XDrv, x: nat) -> bool {
    xheld(d, 0, x) || xheld(d, 1, x) || xheld(d, 2, x) || xheld(d, 3, x) || xheld(d, 4, x)
        || xheld(d, 5, x)
}

/// The sizes of the records, and the tree's invariants.
pub open spec fn xbasic(a: AbsState, d: XDrv) -> bool {
    &&& ti(a)
    &&& root_ok(a)
    &&& d.tags.len() == a.count
    &&& d.hold.len() == 6
    &&& d.roots.len() == 14
    &&& d.s.tree_older.len() == 14
    &&& d.s.tree_count <= WATCHED_MAX_TREES
}

/// Slot `j`: the tag it holds (a `Cell` exactly when the slot's `cell` bit is set; `W` and `T`
/// hold none) and its tree. An empty slot has no `cell` bit.
pub open spec fn xslot_ok(a: AbsState, d: XDrv, j: int) -> bool {
    let x = kslot(d.s, j);
    let h = d.hold[j];
    &&& x.chosen ==> {
        &&& h < a.count
        &&& h != 0
        &&& a.nodes[h].cell == (d.s.cell & kbit(j) != 0u8)
        &&& d.tags[h as int] == (0x40u8 | x.anc)
        &&& x.anc < 64
        &&& (x.tree == 0) == a.nodes[h].main
        &&& x.tree != 0 ==> 1 <= x.tree <= d.s.tree_count && a.nodes[h].ancestors.contains(
            d.roots[x.tree as int])
    }
    &&& !x.chosen ==> d.s.cell & kbit(j) == 0u8
    &&& j < 2 ==> d.s.cell & kbit(j) == 0u8
}

/// Bit `i` of slot `j`'s `anc`.
pub open spec fn xanc_ok(a: AbsState, d: XDrv, j: int, i: int) -> bool {
    kslot(d.s, j).chosen ==> ((kslot(d.s, j).anc & kbit(i) != 0u8) == (kslot(d.s, i).chosen
        && a.nodes[d.hold[j]].ancestors.contains(d.hold[i])))
}

/// Two filled slots hold different tags.
pub open spec fn xinj(d: XDrv, i: int, j: int) -> bool {
    kslot(d.s, i).chosen && kslot(d.s, j).chosen && i != j ==> d.hold[i] != d.hold[j]
}

/// The root of wildcard tree `i`.
pub open spec fn xroot_ok(a: AbsState, d: XDrv, i: int) -> bool {
    1 <= i <= d.s.tree_count ==> {
        &&& d.roots[i] < a.count
        &&& !a.nodes[d.roots[i]].main
        &&& !a.nodes[d.roots[i]].cell
        &&& forall|u: nat| #[trigger] a.nodes[d.roots[i]].ancestors.contains(u) ==> u == d.roots[i]
    }
}

/// Two wildcard trees have different roots, the later one younger.
pub open spec fn xroots_inj(d: XDrv, i: int, i2: int) -> bool {
    &&& 1 <= i <= d.s.tree_count && 1 <= i2 <= d.s.tree_count && i != i2 ==> d.roots[i]
        != d.roots[i2]
    &&& 1 <= i < i2 <= d.s.tree_count ==> d.roots[i] < d.roots[i2]
}

/// Bit `j` of `tree_older[i]`.
pub open spec fn xolder_ok(a: AbsState, d: XDrv, i: int, j: int) -> bool {
    1 <= i <= d.s.tree_count ==> ((d.s.tree_older[i] & kbit(j) != 0u8) == (kslot(d.s, j).chosen
        && d.hold[j] < d.roots[i]))
}

/// The code's tag of tag `e` of the tree: its `below` is the slots above `e` (a
/// `Cell` slot included), its tree `e`'s tree; a slot's own reference (a `Cell` slot's too) names
/// the slot that holds `e`, a `Cell` mark the slot it was reborrowed from (`WATCHED_ROOT_CELL_TAG`
/// a `Cell` of the root); the unknown tag stands only for tags of wildcard trees below no slot.
pub open spec fn xtag_ok(a: AbsState, d: XDrv, e: nat) -> bool {
    let c = d.tags[e as int];
    let x = eff(a, e);
    let s = d.s;
    &&& c <= 0xCDu8 || c == WATCHED_UNKNOWN_TAG
    &&& c == WATCHED_UNKNOWN_TAG ==> !a.nodes[x].main && forall|j: int|
        0 <= j < 6 && #[trigger] kslot(s, j).chosen ==> !a.nodes[x].ancestors.contains(d.hold[j])
            && !a.nodes[e].ancestors.contains(d.hold[j])
    &&& c <= 0xCDu8 ==> {
        &&& forall|j: int|
            0 <= j < 6 ==> ((#[trigger] (kbelow(c) & kbit(j)) != 0u8) == (kslot(s, j).chosen
                && a.nodes[e].ancestors.contains(d.hold[j])))
        &&& (ktree_of(s, c) == 0) == a.nodes[x].main
        &&& ktree_of(s, c) != 0 ==> 1 <= ktree_of(s, c) <= s.tree_count
            && a.nodes[x].ancestors.contains(d.roots[ktree_of(s, c) as int])
        &&& (c == 0) == (e == 0)
        &&& 0x40u8 <= c < 0xC0u8 && c != 0x80u8 ==> kslot_of(s, kbelow(c)) != 0u8
        &&& 0x40u8 <= c < 0x80u8 ==> forall|j: int|
            0 <= j < 6 && #[trigger] kslot(s, j).chosen && kslot(s, j).anc == kbelow(c)
                ==> d.hold[j] == e
        &&& 0x80u8 <= c < 0xC0u8 ==> a.nodes[e].cell
        &&& (c < 0x40u8 && c != 0) || c >= 0xC0u8 ==> !xany(d, x) && !xany(d, e)
    }
}

/// The structure of the code's state against the tree's, without the exposures.
#[verifier::opaque]
pub open spec fn xstr(a: AbsState, d: XDrv) -> bool {
    &&& xbasic(a, d)
    &&& forall|j: int| 0 <= j < 6 ==> #[trigger] xslot_ok(a, d, j)
    &&& forall|j: int, i: int| 0 <= j < 6 && 0 <= i < 6 ==> #[trigger] xanc_ok(a, d, j, i)
    &&& forall|i: int, j: int| 0 <= i < 6 && 0 <= j < 6 ==> #[trigger] xinj(d, i, j)
    &&& forall|i: int| 1 <= i <= 13 ==> #[trigger] xroot_ok(a, d, i)
    &&& forall|i: int, i2: int| 1 <= i <= 13 && 1 <= i2 <= 13 ==> #[trigger] xroots_inj(d, i, i2)
    &&& forall|i: int, j: int| 1 <= i <= 13 && 0 <= j < 6 ==> #[trigger] xolder_ok(a, d, i, j)
    &&& forall|e: nat| e < a.count ==> #[trigger] xtag_ok(a, d, e)
}

/// Slot `j`'s exposure.
pub open spec fn xslot_exp(a: AbsState, d: XDrv, j: int) -> bool {
    if kslot(d.s, j).chosen {
        kslot(d.s, j).exposed == a.nodes[d.hold[j]].exposed
    } else {
        !kslot(d.s, j).exposed
    }
}

/// `x`, an exposed `Cell` no slot holds, recorded in slot `j`'s `cexposed`: it is below `j`'s
/// tag with no other slot in between, and no wildcard tree's root lies between the two.
pub open spec fn xcrep(a: AbsState, d: XDrv, x: nat, j: int) -> bool {
    &&& x < a.count
    &&& a.nodes[x].cell
    &&& a.nodes[x].exposed
    &&& a.nodes[x].ancestors.contains(d.hold[j])
    &&& forall|i: int|
        0 <= i < 6 && #[trigger] kslot(d.s, i).chosen && a.nodes[x].ancestors.contains(d.hold[i])
            ==> a.nodes[d.hold[j]].ancestors.contains(d.hold[i])
    &&& forall|i: int|
        1 <= i <= d.s.tree_count ==> (x < #[trigger] d.roots[i]) == (d.hold[j] < d.roots[i])
}

/// An exposed `Cell` recorded in some slot's `cexposed`.
pub open spec fn xcexp(a: AbsState, d: XDrv, x: nat) -> bool {
    exists|j: int|
        0 <= j < 6 && kslot(d.s, j).chosen && (d.s.cexposed & kbit(j)) != 0u8 && #[trigger] xcrep(
            a, d, x, j)
}

/// `x`, an exposed `Cell` of the root below no slot, older than every wildcard tree: recorded
/// as the root (`root_exposed`).
pub open spec fn xcroot(a: AbsState, d: XDrv, x: nat) -> bool {
    &&& x < a.count
    &&& a.nodes[x].cell
    &&& a.nodes[x].exposed
    &&& a.nodes[x].main
    &&& forall|i: int|
        0 <= i < 6 && #[trigger] kslot(d.s, i).chosen ==> !a.nodes[x].ancestors.contains(d.hold[i])
    &&& forall|i: int| 1 <= i <= d.s.tree_count ==> x < #[trigger] d.roots[i]
}

/// The exposed tags: the slots', the root and the `Cell`s recorded as the root
/// (`root_exposed`), the `Cell`s recorded in a slot's `cexposed`, and others only with
/// `many_exposed` or `unknown_exposed`.
pub open spec fn xexp(a: AbsState, d: XDrv) -> bool {
    &&& a.nodes[0nat].exposed ==> d.s.root_exposed
    &&& d.s.root_exposed ==> a.nodes[0nat].exposed || exists|x: nat| #[trigger] xcroot(a, d, x)
    &&& a.unknown_exposed ==> d.s.unknown_exposed
    &&& forall|x: nat|
        #![trigger a.nodes[x].exposed]
        x < a.count && a.nodes[x].exposed && x != 0 ==> d.s.many_exposed || (d.s.unknown_exposed
            && !a.nodes[x].main) || xany(d, x) || (d.s.root_exposed && xcroot(a, d, x)) || xcexp(
            a, d, x)
    &&& forall|j: int|
        0 <= j < 6 && #[trigger] (d.s.cexposed & kbit(j)) != 0u8 ==> kslot(d.s, j).chosen && exists|
            x: nat|
            xcrep(a, d, x, j)
}

#[verifier::opaque]
pub open spec fn xexr(a: AbsState, d: XDrv) -> bool {
    &&& forall|j: int| 0 <= j < 6 ==> #[trigger] xslot_exp(a, d, j)
    &&& xexp(a, d)
}

/// Phase 1's relation.
pub open spec fn xrel(a: AbsState, d: XDrv) -> bool {
    xstr(a, d) && xexr(a, d)
}

// =============================================================================================
// The exposed `Cell`s' records
// =============================================================================================

/// A later state: the old tags keep their places and exposures (exposures only grow), the old
/// slots and trees are kept, and the new slots and trees hold new tags.
pub open spec fn xgrow_node(a: AbsState, b: AbsState, t: nat) -> bool {
    &&& b.nodes[t].ancestors == a.nodes[t].ancestors
    &&& b.nodes[t].cell == a.nodes[t].cell
    &&& b.nodes[t].main == a.nodes[t].main
    &&& a.nodes[t].exposed ==> b.nodes[t].exposed
}

pub open spec fn xgrow_slot(a: AbsState, d: XDrv, d2: XDrv, i: int) -> bool {
    &&& kslot(d.s, i).chosen ==> kslot(d2.s, i).chosen && d2.hold[i] == d.hold[i]
    &&& kslot(d2.s, i).chosen && !kslot(d.s, i).chosen ==> d2.hold[i] >= a.count
}

pub open spec fn xgrow_root(a: AbsState, d: XDrv, d2: XDrv, i: int) -> bool {
    &&& 1 <= i <= d.s.tree_count ==> d2.roots[i] == d.roots[i]
    &&& d.s.tree_count < i <= d2.s.tree_count ==> d2.roots[i] >= a.count
}

pub open spec fn xgrow(a: AbsState, d: XDrv, b: AbsState, d2: XDrv) -> bool {
    &&& a.count <= b.count
    &&& forall|t: nat| t < a.count ==> #[trigger] xgrow_node(a, b, t)
    &&& forall|i: int| 0 <= i < 6 ==> #[trigger] xgrow_slot(a, d, d2, i)
    &&& d.s.tree_count <= d2.s.tree_count
    &&& forall|i: int| #[trigger] xgrow_root(a, d, d2, i)
}

/// A `Cell` recorded in a slot's `cexposed` stays recorded in a later state.
pub proof fn lemma_xcrep_grow(a: AbsState, d: XDrv, b: AbsState, d2: XDrv, x: nat, j: int)
    requires
        ti(a),
        xgrow(a, d, b, d2),
        xcrep(a, d, x, j),
        0 <= j < 6,
        kslot(d.s, j).chosen,
        d.hold[j] < a.count,
    ensures
        xcrep(b, d2, x, j),
{
    let h = d.hold[j];
    assert(xgrow_node(a, b, x));
    assert(xgrow_node(a, b, h));
    assert(xgrow_slot(a, d, d2, j));
    assert(d2.hold[j] == h);
    assert forall|i: int|
        0 <= i < 6 && #[trigger] kslot(d2.s, i).chosen && b.nodes[x].ancestors.contains(d2.hold[i])
            implies b.nodes[d2.hold[j]].ancestors.contains(d2.hold[i]) by {
        assert(xgrow_slot(a, d, d2, i));
        if kslot(d.s, i).chosen {
            assert(d2.hold[i] == d.hold[i]);
        } else {
            assert(d2.hold[i] >= a.count);
            lemma_ti_pair(a, x, d2.hold[i]);
        }
    }
    assert forall|i: int| 1 <= i <= d2.s.tree_count implies (x < #[trigger] d2.roots[i]) == (
    d2.hold[j] < d2.roots[i]) by {
        assert(xgrow_root(a, d, d2, i));
        if i <= d.s.tree_count {
            assert(d2.roots[i] == d.roots[i]);
        } else {
            assert(d2.roots[i] >= a.count);
        }
    }
}

/// A `Cell` recorded as the root stays recorded in a later state.
pub proof fn lemma_xcroot_grow(a: AbsState, d: XDrv, b: AbsState, d2: XDrv, x: nat)
    requires
        ti(a),
        xgrow(a, d, b, d2),
        xcroot(a, d, x),
    ensures
        xcroot(b, d2, x),
{
    assert(xgrow_node(a, b, x));
    assert forall|i: int| 0 <= i < 6 && #[trigger] kslot(d2.s, i).chosen implies !b.nodes[
        x].ancestors.contains(d2.hold[i]) by {
        assert(xgrow_slot(a, d, d2, i));
        if kslot(d.s, i).chosen {
            assert(d2.hold[i] == d.hold[i]);
        } else {
            assert(d2.hold[i] >= a.count);
            if a.nodes[x].ancestors.contains(d2.hold[i]) {
                lemma_ti_pair(a, x, d2.hold[i]);
            }
        }
    }
    assert forall|i: int| 1 <= i <= d2.s.tree_count implies x < #[trigger] d2.roots[i] by {
        assert(xgrow_root(a, d, d2, i));
        if i <= d.s.tree_count {
            assert(d2.roots[i] == d.roots[i]);
        } else {
            assert(d2.roots[i] >= a.count);
        }
    }
}

/// The records of the exposed `Cell`s carry over to a later state whose `cexposed` keeps the
/// bits of the filled slots and whose `root_exposed` stays set.
pub proof fn lemma_xcexp_grow(a: AbsState, d: XDrv, b: AbsState, d2: XDrv, x: nat)
    requires
        ti(a),
        xgrow(a, d, b, d2),
        xcexp(a, d, x),
        forall|j: int| 0 <= j < 6 && kslot(d.s, j).chosen ==> d.hold[j] < a.count,
        forall|j: int|
            0 <= j < 6 && kslot(d.s, j).chosen && #[trigger] (d.s.cexposed & kbit(j)) != 0u8
                ==> (d2.s.cexposed & kbit(j)) != 0u8,
    ensures
        xcexp(b, d2, x),
{
    let j = choose|j: int|
        0 <= j < 6 && kslot(d.s, j).chosen && (d.s.cexposed & kbit(j)) != 0u8 && #[trigger] xcrep(
            a, d, x, j);
    lemma_xcrep_grow(a, d, b, d2, x, j);
    assert(xgrow_slot(a, d, d2, j));
    assert(kslot(d2.s, j).chosen);
    assert(xcrep(b, d2, x, j));
}

// =============================================================================================
// Bits of the six slots
// =============================================================================================

/// Bit `j` of an `m6` mask.
pub proof fn lemma_m6_kbit(a0: bool, a1: bool, a2: bool, a3: bool, a4: bool, a5: bool, j: int)
    requires
        0 <= j < 6,
    ensures
        (m6(a0, a1, a2, a3, a4, a5) & kbit(j) != 0u8) == (if j == 0 {
            a0
        } else if j == 1 {
            a1
        } else if j == 2 {
            a2
        } else if j == 3 {
            a3
        } else if j == 4 {
            a4
        } else {
            a5
        }),
{
    lemma_m6_bit6(a0, a1, a2, a3, a4, a5);
}

/// `kchosen`, `kexposed`, `kmaybe_disabled` bit by bit.
pub proof fn lemma_kmasks_j(s: KState, j: int)
    requires
        0 <= j < 6,
    ensures
        (kchosen(s) & kbit(j) != 0u8) == kslot(s, j).chosen,
        (kexposed(s) & kbit(j) != 0u8) == kslot(s, j).exposed,
        (kmaybe_disabled(s) & kbit(j) != 0u8) == kslot(s, j).maybe_disabled,
{
    lemma_m6_kbit(s.w.chosen, s.t.chosen, s.e1.chosen, s.e2.chosen, s.e3.chosen, s.e4.chosen, j);
    lemma_m6_kbit(s.w.exposed, s.t.exposed, s.e1.exposed, s.e2.exposed, s.e3.exposed,
        s.e4.exposed, j);
    lemma_m6_kbit(s.w.maybe_disabled, s.t.maybe_disabled, s.e1.maybe_disabled,
        s.e2.maybe_disabled, s.e3.maybe_disabled, s.e4.maybe_disabled, j);
}

/// A mask below 64 is the set of its six bits.
pub proof fn lemma_kbits_eq(x: u8, y: u8)
    requires
        x < 64,
        y < 64,
        forall|j: int| 0 <= j < 6 ==> ((x & #[trigger] kbit(j) != 0u8) == (y & kbit(j) != 0u8)),
    ensures
        x == y,
{
    assert((x & kbit(0) != 0u8) == (y & kbit(0) != 0u8));
    assert((x & kbit(1) != 0u8) == (y & kbit(1) != 0u8));
    assert((x & kbit(2) != 0u8) == (y & kbit(2) != 0u8));
    assert((x & kbit(3) != 0u8) == (y & kbit(3) != 0u8));
    assert((x & kbit(4) != 0u8) == (y & kbit(4) != 0u8));
    assert((x & kbit(5) != 0u8) == (y & kbit(5) != 0u8));
    assert(x == y) by (bit_vector)
        requires
            x < 64,
            y < 64,
            (x & 1u8 != 0u8) == (y & 1u8 != 0u8),
            (x & 2u8 != 0u8) == (y & 2u8 != 0u8),
            (x & 4u8 != 0u8) == (y & 4u8 != 0u8),
            (x & 8u8 != 0u8) == (y & 8u8 != 0u8),
            (x & 16u8 != 0u8) == (y & 16u8 != 0u8),
            (x & 32u8 != 0u8) == (y & 32u8 != 0u8),
    ;
}

/// The bits of `0x40 | b`, `b & 63`, `kbelow`.
pub proof fn lemma_kbelow_bits(b: u8)
    requires
        b < 64,
    ensures
        kbelow(0x40u8 | b) == b,
        0x40u8 <= (0x40u8 | b) < 0x80u8,
        kbelow(b) == b,
        b < 0xC0u8,
{
    assert((0x40u8 | b) & 63u8 == b && 0x40u8 <= (0x40u8 | b) && (0x40u8 | b) < 0x80u8 && b & 63u8
        == b) by (bit_vector)
        requires
            b < 64,
    ;
}

/// `kbelow` is below 64, and the tag's kind.
pub proof fn lemma_kbelow_lt(c: u8)
    ensures
        kbelow(c) < 64,
        c < 0x40u8 ==> kbelow(c) == c,
        0x40u8 <= c < 0x80u8 ==> c == (0x40u8 | kbelow(c)),
        0x80u8 <= c < 0xC0u8 ==> kbelow((c - 0x40u8) as u8) == kbelow(c) && 0x40u8 <= (c
            - 0x40u8) as u8 && ((c - 0x40u8) as u8) < 0x80u8,
        0x40u8 <= c < 0x80u8 ==> kbelow((c + 0x40u8) as u8) == kbelow(c) && 0x80u8 <= (c
            + 0x40u8) as u8 && ((c + 0x40u8) as u8) < 0xC0u8,
{
    assert(c & 63u8 < 64u8) by (bit_vector);
    assert(c < 0x40u8 ==> c & 63u8 == c) by (bit_vector);
    assert(0x40u8 <= c && c < 0x80u8 ==> c == (0x40u8 | (c & 63u8))) by (bit_vector);
    assert(0x80u8 <= c && c < 0xC0u8 ==> ((c - 0x40u8) as u8) & 63u8 == c & 63u8) by (bit_vector);
    assert(0x40u8 <= c && c < 0x80u8 ==> ((c + 0x40u8) as u8) & 63u8 == c & 63u8) by (bit_vector);
}

// =============================================================================================
// Events that keep the structure
// =============================================================================================

/// The fields of a slot that the structure reads.
pub open spec fn kslot_same(x: WatchedSlot, y: WatchedSlot) -> bool {
    &&& y.chosen == x.chosen
    &&& y.anc == x.anc
    &&& y.tree == x.tree
    &&& y.exposed == x.exposed
}

/// The code's state keeps its structure: the slots' tags and trees, the trees, the exposures.
pub open spec fn kshape(s: KState, s2: KState) -> bool {
    &&& kslot_same(s.w, s2.w) && kslot_same(s.t, s2.t) && kslot_same(s.e1, s2.e1)
    &&& kslot_same(s.e2, s2.e2) && kslot_same(s.e3, s2.e3) && kslot_same(s.e4, s2.e4)
    &&& s2.tree_count == s.tree_count && s2.tree_older == s.tree_older
    &&& s2.root_exposed == s.root_exposed && s2.unknown_exposed == s.unknown_exposed
    &&& s2.many_exposed == s.many_exposed && s2.exposed_values == s.exposed_values
    &&& s2.expose_slots == s.expose_slots
    &&& s2.cell == s.cell && s2.cexposed == s.cexposed
}

/// The tree keeps its structure: the places of the tags and their exposure.
pub open spec fn tshape(a: AbsState, b: AbsState) -> bool {
    &&& b.count == a.count
    &&& b.unknown_exposed == a.unknown_exposed
    &&& forall|t: nat|
        t < a.count ==> #[trigger] same_shape(b.nodes[t], a.nodes[t]) && b.nodes[t].exposed
            == a.nodes[t].exposed
}

pub proof fn lemma_kshape_refl(s: KState)
    ensures
        kshape(s, s),
{
}

pub proof fn lemma_kshape_trans(s1: KState, s2: KState, s3: KState)
    requires
        kshape(s1, s2),
        kshape(s2, s3),
    ensures
        kshape(s1, s3),
{
}

/// The structure's fields of slot `j` and the masks built from them.
pub proof fn lemma_kshape_j(s: KState, s2: KState, j: int)
    requires
        kshape(s, s2),
        0 <= j < 6,
    ensures
        kslot_same(kslot(s, j), kslot(s2, j)),
{
}

pub proof fn lemma_kshape_masks(s: KState, s2: KState, c: u8, x: u8, i: u8)
    requires
        kshape(s, s2),
    ensures
        ktree_of(s2, c) == ktree_of(s, c),
        kslot_of(s2, x) == kslot_of(s, x),
        kchosen(s2) == kchosen(s),
        kexposed(s2) == kexposed(s),
        ktree_slots(s2, i) == ktree_slots(s, i),
        kwild_slots(s2) == kwild_slots(s),
        kholders(s2, x) == kholders(s, x),
{
}

pub proof fn lemma_kapply_kshape(s: KState, l: u8, f: u8, wr: bool)
    ensures
        kshape(s, kapply(s, l, f, wr).1),
{
    hide(kapply);
    hide(step_fn);
    lemma_kapply_shape(s, l, f, wr);
    let ok = kapply(s, l, f, wr).0 == WATCHED_OK;
    let c = s.cell;
    lemma_slot_keep(s.w, s.w.chosen && l & 1 != 0 && c & 1 == 0 && ok, s.w.chosen && f & 1 != 0
        && c & 1 == 0 && ok, wr);
    lemma_slot_keep(s.t, s.t.chosen && l & 2 != 0 && c & 2 == 0 && ok, s.t.chosen && f & 2 != 0
        && c & 2 == 0 && ok, wr);
    lemma_slot_keep(s.e1, s.e1.chosen && l & 4 != 0 && c & 4 == 0 && ok, s.e1.chosen && f & 4
        != 0 && c & 4 == 0 && ok, wr);
    lemma_slot_keep(s.e2, s.e2.chosen && l & 8 != 0 && c & 8 == 0 && ok, s.e2.chosen && f & 8
        != 0 && c & 8 == 0 && ok, wr);
    lemma_slot_keep(s.e3, s.e3.chosen && l & 16 != 0 && c & 16 == 0 && ok, s.e3.chosen && f & 16
        != 0 && c & 16 == 0 && ok, wr);
    lemma_slot_keep(s.e4, s.e4.chosen && l & 32 != 0 && c & 32 == 0 && ok, s.e4.chosen && f & 32
        != 0 && c & 32 == 0 && ok, wr);
}

pub proof fn lemma_kwrote_slot_same(x: WatchedSlot, w: bool)
    ensures
        kslot_same(x, kwrote_slot(x, w)),
{
}

pub proof fn lemma_kwrote_kshape(s: KState, w: bool)
    ensures
        kshape(s, kwrote(s, w)),
{
    hide(kwrote_slot);
    lemma_kwrote_slot_same(s.w, w);
    lemma_kwrote_slot_same(s.t, w);
    lemma_kwrote_slot_same(s.e1, w);
    lemma_kwrote_slot_same(s.e2, w);
    lemma_kwrote_slot_same(s.e3, w);
    lemma_kwrote_slot_same(s.e4, w);
}

pub proof fn lemma_kkeep_kshape(s: KState, keep: u8)
    ensures
        kshape(s, kkeep(s, keep)),
{
}

pub proof fn lemma_kwild_kshape(s: KState, wr: bool, own: u8, older: u8, has_older: bool,
    local0: u8, foreign0: u8)
    ensures
        kshape(s, kwild(s, wr, own, older, has_older, local0, foreign0).1),
{
    hide(kapply);
    hide(kwild_pre);
    hide(kwild_local);
    hide(kwild_foreign);
    hide(kcands);
    hide(kkeep);
    hide(kkept);
    let pre = kwild_pre(s, wr, own, older, has_older);
    let go = pre == WATCHED_OK;
    let gom: u8 = if go { 0xFFu8 } else { 0u8 };
    let l = (local0 | kwild_local(s, wr, own)) & gom;
    let f = (foreign0 | kwild_foreign(s, wr, own, older, has_older)) & gom;
    lemma_kapply_kshape(s, l, f, wr && go);
    let r = kapply(s, l, f, wr && go);
    lemma_kkeep_kshape(r.1, kkept(s, wr, local0));
    lemma_kshape_trans(s, r.1, kkeep(r.1, kkept(s, wr, local0)));
}

pub proof fn lemma_kaccess_kshape(s: KState, tag: u8, wr: bool, mw: bool)
    ensures
        kshape(s, kaccess(s, tag, wr, mw).1),
{
    hide(kapply);
    hide(kwild);
    hide(ktree_of);
    hide(ktree_slots);
    hide(kwrote);
    let known = tag <= 0xCD;
    let mask = if known { 63u8 } else { 0u8 };
    let below = kbelow(tag);
    lemma_kapply_kshape(s, below, !below & mask, wr);
    let tree = ktree_of(s, tag);
    let own = ktree_slots(s, tree);
    let older = if tree < 14 { s.tree_older[tree as int] } else { 0u8 };
    lemma_kwild_kshape(s, wr, 0, 0, false, 0, 0);
    lemma_kwild_kshape(s, wr, own, older, true, below, own & !below);
    let r = kapply(s, below, !below & mask, wr);
    let wrote = known && r.0 == WATCHED_OK && wr;
    lemma_kwrote_kshape(r.1, wrote);
    lemma_kshape_trans(s, r.1, kwrote(r.1, wrote));
    lemma_kshape_refl(s);
}

pub proof fn lemma_kdealloc_kshape(s: KState, tag: u8, mw: bool)
    ensures
        kshape(s, kdealloc(s, tag, mw).1),
{
    hide(kaccess);
    lemma_kaccess_kshape(s, tag, true, mw);
}

pub proof fn lemma_kskip_slot_same(x: WatchedSlot, skipped: bool, above: bool, wild: bool)
    ensures
        kslot_same(x, kskip_slot(x, skipped, above, wild)),
{
}

pub proof fn lemma_kend_skip_kshape(s: KState, tag: u8)
    ensures
        kshape(s, kend_skip(s, tag)),
{
    hide(kend_plan);
    hide(kskip_slot);
    let p = kend_plan(s, tag);
    let c = s.cell;
    lemma_kskip_slot_same(s.w, p.skipped && c & 1 == 0, p.below & 1 != 0, p.wild_slots & 1 != 0);
    lemma_kskip_slot_same(s.t, p.skipped && c & 2 == 0, p.below & 2 != 0, p.wild_slots & 2 != 0);
    lemma_kskip_slot_same(s.e1, p.skipped && c & 4 == 0, p.below & 4 != 0, p.wild_slots & 4
        != 0);
    lemma_kskip_slot_same(s.e2, p.skipped && c & 8 == 0, p.below & 8 != 0, p.wild_slots & 8
        != 0);
    lemma_kskip_slot_same(s.e3, p.skipped && c & 16 == 0, p.below & 16 != 0, p.wild_slots & 16
        != 0);
    lemma_kskip_slot_same(s.e4, p.skipped && c & 32 == 0, p.below & 32 != 0, p.wild_slots & 32
        != 0);
}

pub proof fn lemma_kunprotect_kshape(s: KState, ends: u8)
    ensures
        kshape(s, kunprotect(s, ends)),
{
}

pub proof fn lemma_kend_kshape(s: KState, tag: u8)
    ensures
        kshape(s, kend(s, tag).1),
{
    hide(kapply);
    hide(kend_plan);
    hide(kend_acc);
    hide(kend_skip);
    hide(kunprotect);
    let p = kend_plan(s, tag);
    let s1 = kend_skip(s, tag);
    lemma_kend_skip_kshape(s, tag);
    let a = kend_acc(s, s1, tag);
    lemma_kapply_kshape(s1, a.local, a.foreign, a.go && a.is_write);
    let r = kapply(s1, a.local, a.foreign, a.go && a.is_write);
    lemma_kunprotect_kshape(r.1, p.ends);
    lemma_kshape_trans(s, s1, r.1);
    lemma_kshape_trans(s, r.1, kunprotect(r.1, p.ends));
}

/// An access the tree accepts keeps its structure.
pub proof fn lemma_access_tshape(a: AbsState, p: TPtr, wr: bool)
    requires
        ti(a),
        tree_access(a, p, wr) is Ok,
    ensures
        tshape(a, tree_access(a, p, wr)->Ok_0),
{
    hide(wild_access);
    lemma_access_place(a, p, wr);
    let b = tree_access(a, p, wr)->Ok_0;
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
    assert forall|t: nat| t < a.count implies #[trigger] same_shape(b.nodes[t], a.nodes[t])
        && b.nodes[t].exposed == a.nodes[t].exposed by {
        assert(same_place(b.nodes[t], a.nodes[t]));
    }
}

/// A protector end the tree accepts keeps its structure.
pub proof fn lemma_end_tshape(a: AbsState, q: nat)
    requires
        tree_end(a, q) is Ok,
    ensures
        tshape(a, tree_end(a, q)->Ok_0),
{
    let b = tree_end(a, q)->Ok_0;
    if q < a.count && end_cond(a.nodes[q]) && a.nodes[q].main {
        let l = local_set(a, q);
        let f = end_foreign(a, q);
        let k = a.nodes[q].perm == Perm::Active;
        lemma_tapply(a, l, f, k);
        let c = tapply(a, l, f, k)->Some_0;
        assert forall|t: nat| t < a.count implies #[trigger] same_shape(b.nodes[t], a.nodes[t])
            && b.nodes[t].exposed == a.nodes[t].exposed by {
            assert(same_place(c.nodes[t], a.nodes[t]));
        }
    }
}


// ---------------------------------------------------------------------------------------------
// Transfer of the relation
// ---------------------------------------------------------------------------------------------

/// The places of the tree's tags are unchanged.
pub open spec fn tplace(a: AbsState, b: AbsState) -> bool {
    &&& b.count == a.count
    &&& forall|t: nat| t < a.count ==> #[trigger] same_shape(b.nodes[t], a.nodes[t])
}

/// The slots' tags and trees, and the trees, are unchanged.
pub open spec fn kslot_place(x: WatchedSlot, y: WatchedSlot) -> bool {
    &&& y.chosen == x.chosen
    &&& y.anc == x.anc
    &&& y.tree == x.tree
}

pub open spec fn kplace(s: KState, s2: KState) -> bool {
    &&& kslot_place(s.w, s2.w) && kslot_place(s.t, s2.t) && kslot_place(s.e1, s2.e1)
    &&& kslot_place(s.e2, s2.e2) && kslot_place(s.e3, s2.e3) && kslot_place(s.e4, s2.e4)
    &&& s2.tree_count == s.tree_count && s2.tree_older == s.tree_older
    &&& s2.cell == s.cell
}

pub proof fn lemma_kplace_j(s: KState, s2: KState, j: int)
    requires
        kplace(s, s2),
        0 <= j < 6,
    ensures
        kslot_place(kslot(s, j), kslot(s2, j)),
{
}

pub proof fn lemma_kplace_masks(s: KState, s2: KState, c: u8, x: u8, i: u8)
    requires
        kplace(s, s2),
    ensures
        ktree_of(s2, c) == ktree_of(s, c),
        kslot_of(s2, x) == kslot_of(s, x),
        kchosen(s2) == kchosen(s),
        ktree_slots(s2, i) == ktree_slots(s, i),
        kwild_slots(s2) == kwild_slots(s),
        kholders(s2, x) == kholders(s, x),
{
}

pub proof fn lemma_kshape_kplace(s: KState, s2: KState)
    requires
        kshape(s, s2),
    ensures
        kplace(s, s2),
{
}

pub proof fn lemma_tshape_tplace(a: AbsState, b: AbsState)
    requires
        tshape(a, b),
    ensures
        tplace(a, b),
{
}

/// Every slot keeps whether it is filled and its ancestors.
pub proof fn lemma_kplace_all(s: KState, s2: KState)
    requires
        kplace(s, s2),
    ensures
        forall|j: int|
            0 <= j < 6 ==> #[trigger] kslot(s2, j).chosen == kslot(s, j).chosen && kslot(s2,
                j).anc == kslot(s, j).anc && kslot(s2, j).tree == kslot(s, j).tree,
{
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot(s2, j).chosen == kslot(s,
        j).chosen && kslot(s2, j).anc == kslot(s, j).anc && kslot(s2, j).tree == kslot(s,
        j).tree by {
        lemma_kplace_j(s, s2, j);
    }
}

/// One tag's code tag carries over.
pub proof fn lemma_xtag_place(a: AbsState, d: XDrv, b: AbsState, s2: KState, e: nat)
    requires
        ti(a),
        e < a.count,
        xtag_ok(a, d, e),
        tplace(a, b),
        kplace(d.s, s2),
    ensures
        xtag_ok(b, XDrv { s: s2, ..d }, e),
{
    let d2 = XDrv { s: s2, ..d };
    let c = d.tags[e as int];
    assert(same_shape(b.nodes[e], a.nodes[e]));
    assert(eff(b, e) == eff(a, e));
    let x = eff(a, e);
    lemma_main_sets(a, e, e);
    assert(same_shape(b.nodes[x], a.nodes[x]));
    lemma_kplace_masks(d.s, s2, c, kbelow(c), 0);
    lemma_kplace_all(d.s, s2);
    lemma_kplace_j(d.s, s2, 0);
    lemma_kplace_j(d.s, s2, 1);
    lemma_kplace_j(d.s, s2, 2);
    lemma_kplace_j(d.s, s2, 3);
    lemma_kplace_j(d.s, s2, 4);
    lemma_kplace_j(d.s, s2, 5);
    assert(xany(d2, x) == xany(d, x));
    assert(xany(d2, e) == xany(d, e));
}

/// The structure carries over when neither side changes the places.
pub proof fn lemma_xstr_place(a: AbsState, d: XDrv, b: AbsState, s2: KState)
    requires
        xstr(a, d),
        tplace(a, b),
        kplace(d.s, s2),
        ti(b),
        root_ok(b),
    ensures
        xstr(b, XDrv { s: s2, ..d }),
{
    reveal(xstr);
    let d2 = XDrv { s: s2, ..d };
    lemma_kplace_all(d.s, s2);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xslot_ok(b, d2, j) by {
        assert(xslot_ok(a, d, j));
        if kslot(d.s, j).chosen {
            assert(same_shape(b.nodes[d.hold[j]], a.nodes[d.hold[j]]));
        }
    }
    assert forall|j: int, i: int| 0 <= j < 6 && 0 <= i < 6 implies #[trigger] xanc_ok(b, d2, j,
        i) by {
        assert(xanc_ok(a, d, j, i));
        assert(xslot_ok(a, d, j));
        if kslot(d.s, j).chosen {
            assert(same_shape(b.nodes[d.hold[j]], a.nodes[d.hold[j]]));
        }
    }
    assert forall|i: int, j: int| 0 <= i < 6 && 0 <= j < 6 implies #[trigger] xinj(d2, i, j) by {
        assert(xinj(d, i, j));
    }
    assert forall|i: int| 1 <= i <= 13 implies #[trigger] xroot_ok(b, d2, i) by {
        assert(xroot_ok(a, d, i));
        if 1 <= i <= d.s.tree_count {
            assert(same_shape(b.nodes[d.roots[i]], a.nodes[d.roots[i]]));
        }
    }
    assert forall|i: int, j: int| 1 <= i <= 13 && 0 <= j < 6 implies #[trigger] xolder_ok(b, d2,
        i, j) by {
        assert(xolder_ok(a, d, i, j));
    }
    assert forall|i: int, i2: int| 1 <= i <= 13 && 1 <= i2 <= 13 implies #[trigger] xroots_inj(d2,
        i, i2) by {
        assert(xroots_inj(d, i, i2));
    }
    assert forall|e: nat| e < b.count implies #[trigger] xtag_ok(b, d2, e) by {
        assert(xtag_ok(a, d, e));
        lemma_xtag_place(a, d, b, s2, e);
    }
}

/// A step that keeps the structures is a later state.
pub proof fn lemma_xgrow_shape(a: AbsState, d: XDrv, b: AbsState, s2: KState)
    requires
        tshape(a, b),
        kshape(d.s, s2),
    ensures
        xgrow(a, d, b, XDrv { s: s2, ..d }),
{
    let d2 = XDrv { s: s2, ..d };
    assert forall|t: nat| t < a.count implies #[trigger] xgrow_node(a, b, t) by {
        assert(same_shape(b.nodes[t], a.nodes[t]));
    }
    assert forall|i: int| 0 <= i < 6 implies #[trigger] xgrow_slot(a, d, d2, i) by {
        lemma_kshape_j(d.s, s2, i);
    }
    assert forall|i: int| #[trigger] xgrow_root(a, d, d2, i) by {}
}

/// The exposures carry over when neither side changes them.
pub proof fn lemma_xexr_shape(a: AbsState, d: XDrv, b: AbsState, s2: KState)
    requires
        xstr(a, d),
        xexr(a, d),
        tshape(a, b),
        kshape(d.s, s2),
    ensures
        xexr(b, XDrv { s: s2, ..d }),
{
    reveal(xexr);
    reveal(xstr);
    let d2 = XDrv { s: s2, ..d };
    lemma_xgrow_shape(a, d, b, s2);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xslot_exp(b, d2, j) by {
        lemma_kshape_j(d.s, s2, j);
        assert(xslot_exp(a, d, j));
        assert(xslot_ok(a, d, j));
        if kslot(d.s, j).chosen {
            assert(same_shape(b.nodes[d.hold[j]], a.nodes[d.hold[j]]));
        }
    }
    assert forall|j: int| 0 <= j < 6 && kslot(d.s, j).chosen implies d.hold[j] < a.count by {
        assert(xslot_ok(a, d, j));
    }
    assert(xexp(b, d2)) by {
        assert(0 < a.count);
        assert(same_shape(b.nodes[0nat], a.nodes[0nat]));
        if s2.root_exposed && !b.nodes[0nat].exposed {
            let x = choose|x: nat| #[trigger] xcroot(a, d, x);
            lemma_xcroot_grow(a, d, b, d2, x);
        }
        assert forall|x: nat|
            #![trigger b.nodes[x].exposed]
            x < b.count && b.nodes[x].exposed && x != 0 implies s2.many_exposed || (
            s2.unknown_exposed && !b.nodes[x].main) || xany(d2, x) || (s2.root_exposed && xcroot(
                b, d2, x)) || xcexp(b, d2, x) by {
            assert(same_shape(b.nodes[x], a.nodes[x]));
            assert(a.nodes[x].exposed);
            lemma_kshape_j(d.s, s2, 0);
            lemma_kshape_j(d.s, s2, 1);
            lemma_kshape_j(d.s, s2, 2);
            lemma_kshape_j(d.s, s2, 3);
            lemma_kshape_j(d.s, s2, 4);
            lemma_kshape_j(d.s, s2, 5);
            if xcroot(a, d, x) {
                lemma_xcroot_grow(a, d, b, d2, x);
            }
            if xcexp(a, d, x) {
                lemma_xcexp_grow(a, d, b, d2, x);
            }
        }
        assert forall|j: int|
            0 <= j < 6 && #[trigger] (s2.cexposed & kbit(j)) != 0u8 implies kslot(s2, j).chosen
            && exists|x: nat| xcrep(b, d2, x, j) by {
            lemma_kshape_j(d.s, s2, j);
            let x = choose|x: nat| xcrep(a, d, x, j);
            assert(xslot_ok(a, d, j));
            lemma_xcrep_grow(a, d, b, d2, x, j);
        }
    }
}

/// The relation carries over an event that changes no structure.
pub proof fn lemma_xrel_shape(a: AbsState, d: XDrv, b: AbsState, s2: KState)
    requires
        xrel(a, d),
        tshape(a, b),
        kshape(d.s, s2),
        ti(b),
        root_ok(b),
    ensures
        xrel(b, XDrv { s: s2, ..d }),
{
    lemma_tshape_tplace(a, b);
    lemma_kshape_kplace(d.s, s2);
    lemma_xstr_place(a, d, b, s2);
    lemma_xexr_shape(a, d, b, s2);
}

// =============================================================================================
// Exposures
// =============================================================================================

/// The tree after exposing tag `x`.
pub open spec fn texpose_at(a: AbsState, x: nat) -> AbsState {
    set_node(a, x, Node { exposed: true, ..a.nodes[x] })
}

pub proof fn lemma_texpose_at(a: AbsState, x: nat)
    ensures
        tplace(a, texpose_at(a, x)),
        texpose_at(a, x).unknown_exposed == a.unknown_exposed,
        texpose_at(a, x).nodes[x].exposed,
        forall|t: nat| t != x ==> #[trigger] texpose_at(a, x).nodes[t] == a.nodes[t],
{
}

/// `kexpose` of a slot's own reference: the slots with ancestors `b`.
pub open spec fn kexpose_slot(x: WatchedSlot, b: u8) -> WatchedSlot {
    WatchedSlot { exposed: x.exposed || (x.chosen && x.anc == b), ..x }
}

pub open spec fn kexpose_slots(s: KState, b: u8) -> KState {
    KState {
        w: kexpose_slot(s.w, b),
        t: kexpose_slot(s.t, b),
        e1: kexpose_slot(s.e1, b),
        e2: kexpose_slot(s.e2, b),
        e3: kexpose_slot(s.e3, b),
        e4: kexpose_slot(s.e4, b),
        unknown_exposed: s.unknown_exposed || kslot_of(s, b) == 0u8,
        ..s
    }
}

pub proof fn lemma_kexpose_case_none(s: KState, tag: u8)
    requires
        tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG,
    ensures
        kexpose(s, tag, true) == (true, s),
{
}

pub proof fn lemma_kexpose_case_unknown(s: KState, tag: u8)
    requires
        tag != WATCHED_EXPOSED_TAG && tag != WATCHED_OTHER_TAG && tag > 0xCD,
    ensures
        kexpose(s, tag, true) == (true, KState { unknown_exposed: true, ..s }),
{
}

pub proof fn lemma_kexpose_case_root(s: KState)
    ensures
        kexpose(s, 0, true) == (true, KState { root_exposed: true, ..s }),
{
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn lemma_kexpose_case_slot(s: KState, tag: u8)
    requires
        0x40u8 <= tag < 0x80u8,
    ensures
        kexpose(s, tag, true) == (true, kexpose_slots(s, kbelow(tag))),
{
    hide(kcell_mark_first);
}

/// A `Cell` mark with no wildcard tree created after its slot: the slot's `cexposed`, or for a
/// `Cell` of the root, `root_exposed`.
#[verifier::spinoff_prover]
pub proof fn lemma_kexpose_case_cell(s: KState, tag: u8)
    requires
        0x80u8 <= tag < 0xC0u8,
        kcell_mark_first(s, tag),
    ensures
        kexpose(s, tag, true) == (true, if tag == 0x80u8 {
            KState { root_exposed: true, ..s }
        } else {
            KState {
                cexposed: s.cexposed | kslot_of(s, kbelow(tag)),
                unknown_exposed: s.unknown_exposed || kslot_of(s, kbelow(tag)) == 0u8,
                ..s
            }
        }),
{
    hide(kslot_of);
    assert((tag & 63u8 == 0u8) == (tag == 0x80u8)) by (bit_vector)
        requires
            0x80u8 <= tag < 0xC0u8,
    ;
}

pub proof fn lemma_kexpose_case_other(s: KState, tag: u8)
    requires
        (tag < 0x40u8 && tag != 0) || (0xC0u8 <= tag <= 0xCDu8) || (0x80u8 <= tag < 0xC0u8
            && !kcell_mark_first(s, tag)),
        kexpose(s, tag, true).0,
    ensures
        kexpose(s, tag, true).1 == (KState { many_exposed: true, ..s }),
{
    hide(kslot_of);
    assert(((tag < 0x40u8 && tag != 0) || (0xC0u8 <= tag <= 0xCDu8)) ==> tag >> 6u8 != 2u8)
        by (bit_vector);
}

pub proof fn lemma_kexpose_slot_place(x: WatchedSlot, b: u8)
    ensures
        kslot_place(x, kexpose_slot(x, b)),
        kexpose_slot(x, b).chosen == x.chosen,
{
}

pub proof fn lemma_kexpose_slots_kplace(s: KState, b: u8)
    ensures
        kplace(s, kexpose_slots(s, b)),
        kexpose_slots(s, b).many_exposed == s.many_exposed,
        kslot_of(s, b) != 0u8 ==> kexpose_slots(s, b).unknown_exposed == s.unknown_exposed,
        kexpose_slots(s, b).root_exposed == s.root_exposed,
{
    hide(kexpose_slot);
    lemma_kexpose_slot_place(s.w, b);
    lemma_kexpose_slot_place(s.t, b);
    lemma_kexpose_slot_place(s.e1, b);
    lemma_kexpose_slot_place(s.e2, b);
    lemma_kexpose_slot_place(s.e3, b);
    lemma_kexpose_slot_place(s.e4, b);
}

pub proof fn lemma_kexpose_kplace(s: KState, tag: u8)
    ensures
        kplace(s, kexpose(s, tag, true).1),
{
    hide(kexpose);
    hide(kexpose_slots);
    hide(kcell_mark_first);
    hide(kslot_of);
    if tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG {
        lemma_kexpose_case_none(s, tag);
    } else if tag > 0xCD {
        lemma_kexpose_case_unknown(s, tag);
    } else if tag == 0 {
        lemma_kexpose_case_root(s);
    } else if 0x40u8 <= tag < 0x80u8 {
        lemma_kexpose_case_slot(s, tag);
        lemma_kexpose_slots_kplace(s, kbelow(tag));
    } else if 0x80u8 <= tag < 0xC0u8 && kcell_mark_first(s, tag) {
        lemma_kexpose_case_cell(s, tag);
    } else {
        reveal(kexpose);
    }
}

/// The parts of the structure, one at a time.
pub proof fn lemma_xstr_get(a: AbsState, d: XDrv)
    requires
        xstr(a, d),
    ensures
        xbasic(a, d),
        forall|j: int| 0 <= j < 6 ==> #[trigger] xslot_ok(a, d, j),
        forall|j: int, i: int| 0 <= j < 6 && 0 <= i < 6 ==> #[trigger] xanc_ok(a, d, j, i),
        forall|i: int, j: int| 0 <= i < 6 && 0 <= j < 6 ==> #[trigger] xinj(d, i, j),
        forall|i: int| 1 <= i <= 13 ==> #[trigger] xroot_ok(a, d, i),
        forall|i: int, i2: int| 1 <= i <= 13 && 1 <= i2 <= 13 ==> #[trigger] xroots_inj(d, i, i2),
        forall|i: int, j: int| 1 <= i <= 13 && 0 <= j < 6 ==> #[trigger] xolder_ok(a, d, i, j),
        forall|e: nat| e < a.count ==> #[trigger] xtag_ok(a, d, e),
{
    reveal(xstr);
}

/// One slot's part of the structure, and the tree's invariants.
pub proof fn lemma_xstr_slot(a: AbsState, d: XDrv, j: int)
    requires
        xstr(a, d),
        0 <= j < 6,
    ensures
        xslot_ok(a, d, j),
        ti(a),
        root_ok(a),
{
    reveal(xstr);
}

/// `W` and `T` hold no `Cell`.
pub proof fn lemma_xwt_nocell(a: AbsState, d: XDrv)
    requires
        xstr(a, d),
    ensures
        d.s.cell & kbit(0) == 0u8,
        d.s.cell & kbit(1) == 0u8,
        d.s.cell & 1u8 == 0u8,
        d.s.cell & 2u8 == 0u8,
{
    reveal(xstr);
    assert(xslot_ok(a, d, 0));
    assert(xslot_ok(a, d, 1));
    assert(kbit(0) == 1u8 && kbit(1) == 2u8);
}

pub proof fn lemma_xexr_get(a: AbsState, d: XDrv)
    requires
        xexr(a, d),
    ensures
        forall|j: int| 0 <= j < 6 ==> #[trigger] xslot_exp(a, d, j),
        xexp(a, d),
{
    reveal(xexr);
}

/// A tag the code lost is held by no slot, and it is not the root.
pub proof fn lemma_xunknown_unheld(a: AbsState, d: XDrv, e: nat)
    requires
        xstr(a, d),
        e < a.count,
        d.tags[e as int] == WATCHED_UNKNOWN_TAG,
    ensures
        !xany(d, eff(a, e)),
        eff(a, e) != 0,
        !xany(d, e),
        e != 0,
{
    lemma_xstr_get(a, d);
    let x = eff(a, e);
    assert(xtag_ok(a, d, e));
    assert(root_ok(a));
    assert forall|j: int| 0 <= j < 6 implies !#[trigger] xheld(d, j, x) by {
        if xheld(d, j, x) {
            assert(xslot_ok(a, d, j));
            reveal(ti);
            assert(a.nodes[x].ancestors.contains(x));
        }
    }
    lemma_xheld_kind(a, d, e);
    lemma_main_sets(a, e, e);
}

/// A tag a slot holds has a slot's own-reference tag.
pub proof fn lemma_xheld_kind(a: AbsState, d: XDrv, e: nat)
    requires
        xstr(a, d),
        e < a.count,
        !(0x40u8 <= d.tags[e as int] < 0x80u8),
    ensures
        !xany(d, e),
{
    lemma_xstr_get(a, d);
    assert forall|j: int| 0 <= j < 6 implies !#[trigger] xheld(d, j, e) by {
        if xheld(d, j, e) {
            assert(xslot_ok(a, d, j));
            let anc = kslot(d.s, j).anc;
            assert(0x40u8 <= (0x40u8 | anc) < 0x80u8) by (bit_vector)
                requires
                    anc < 64,
            ;
        }
    }
}

/// The slot that holds the tag of a slot's own reference.
pub proof fn lemma_xslot_of_tag(a: AbsState, d: XDrv, e: nat) -> (i: int)
    requires
        xstr(a, d),
        e < a.count,
        0x40u8 <= d.tags[e as int] < 0x80u8,
    ensures
        0 <= i < 6,
        kslot(d.s, i).chosen,
        kslot(d.s, i).anc == kbelow(d.tags[e as int]),
        d.hold[i] == e,
        forall|j: int| 0 <= j < 6 && #[trigger] xheld(d, j, e) ==> j == i,
{
    reveal(xstr);
    let c = d.tags[e as int];
    let b = kbelow(c);
    assert(xtag_ok(a, d, e));
    assert(c != 0x80u8);
    lemma_kslot_of_has(d.s, b);
    let i: int = if d.s.w.chosen && d.s.w.anc == b {
        0
    } else if d.s.t.chosen && d.s.t.anc == b {
        1
    } else if d.s.e1.chosen && d.s.e1.anc == b {
        2
    } else if d.s.e2.chosen && d.s.e2.anc == b {
        3
    } else if d.s.e3.chosen && d.s.e3.anc == b {
        4
    } else {
        5
    };
    assert(kslot(d.s, i).chosen && kslot(d.s, i).anc == b);
    assert forall|j: int| 0 <= j < 6 && #[trigger] xheld(d, j, e) implies j == i by {
        assert(xinj(d, i, j));
    }
    i
}

/// The slot a `Cell` mark names (not the root's): the only slot whose ancestors are the mark's
/// `below`, which holds an ancestor of the `Cell` other than itself.
pub proof fn lemma_xslot_of_cell(a: AbsState, d: XDrv, e: nat) -> (y: int)
    requires
        xstr(a, d),
        e < a.count,
        0x80u8 < d.tags[e as int] < 0xC0u8,
    ensures
        0 <= y < 6,
        kslot(d.s, y).chosen,
        kslot(d.s, y).anc == kbelow(d.tags[e as int]),
        kslot_of(d.s, kbelow(d.tags[e as int])) == kbit(y),
        a.nodes[e].ancestors.contains(d.hold[y]),
        d.hold[y] < e,
        a.nodes[e].cell,
        forall|i: int|
            0 <= i < 6 && #[trigger] kslot(d.s, i).chosen && a.nodes[e].ancestors.contains(
                d.hold[i]) ==> a.nodes[d.hold[y]].ancestors.contains(d.hold[i]),
{
    lemma_xstr_get(a, d);
    let c = d.tags[e as int];
    let b = kbelow(c);
    assert(xtag_ok(a, d, e));
    lemma_kslot_of_has(d.s, b);
    let y: int = if d.s.w.chosen && d.s.w.anc == b {
        0
    } else if d.s.t.chosen && d.s.t.anc == b {
        1
    } else if d.s.e1.chosen && d.s.e1.anc == b {
        2
    } else if d.s.e2.chosen && d.s.e2.anc == b {
        3
    } else if d.s.e3.chosen && d.s.e3.anc == b {
        4
    } else {
        5
    };
    assert(kslot(d.s, y).chosen && kslot(d.s, y).anc == b);
    let h = d.hold[y];
    assert(xslot_ok(a, d, y));
    assert(xanc_ok(a, d, y, y));
    reveal(ti);
    assert(a.nodes[h].ancestors.contains(h));
    // `y`'s own bit is in `below`: the slot holds an ancestor of `e`.
    assert(b & kbit(y) != 0u8);
    assert(a.nodes[e].ancestors.contains(h));
    lemma_ti_pair(a, e, h);
    lemma_xheld_kind(a, d, e);
    assert(!xheld(d, y, e));
    assert forall|i: int|
        0 <= i < 6 && #[trigger] kslot(d.s, i).chosen && a.nodes[e].ancestors.contains(d.hold[i])
            implies a.nodes[h].ancestors.contains(d.hold[i]) by {
        assert(b & kbit(i) != 0u8);
        assert(xanc_ok(a, d, y, i));
    }
    // No other slot has these ancestors.
    assert forall|j: int| 0 <= j < 6 implies ((kslot_of(d.s, b) & #[trigger] kbit(j)) != 0u8) == (
    j == y) by {
        lemma_m6_kbit(d.s.w.chosen && d.s.w.anc == b, d.s.t.chosen && d.s.t.anc == b,
            d.s.e1.chosen && d.s.e1.anc == b, d.s.e2.chosen && d.s.e2.anc == b, d.s.e3.chosen
            && d.s.e3.anc == b, d.s.e4.chosen && d.s.e4.anc == b, j);
        lemma_kbit_pair(y, j);
        if kslot(d.s, j).chosen && kslot(d.s, j).anc == b && j != y {
            assert(xanc_ok(a, d, j, y));
            assert(xanc_ok(a, d, j, j));
            assert(xanc_ok(a, d, y, j));
            assert(xslot_ok(a, d, j));
            assert(a.nodes[d.hold[j]].ancestors.contains(d.hold[j]));
            assert(a.nodes[d.hold[j]].ancestors.contains(h));
            assert(a.nodes[h].ancestors.contains(d.hold[j]));
            lemma_ti_pair(a, d.hold[j], h);
            lemma_ti_pair(a, h, d.hold[j]);
            assert(xinj(d, j, y));
        }
    }
    lemma_m6_bit6(d.s.w.chosen && d.s.w.anc == b, d.s.t.chosen && d.s.t.anc == b, d.s.e1.chosen
        && d.s.e1.anc == b, d.s.e2.chosen && d.s.e2.anc == b, d.s.e3.chosen && d.s.e3.anc == b,
        d.s.e4.chosen && d.s.e4.anc == b);
    lemma_kbit_nonzero(0u8, y);
    assert forall|j: int| 0 <= j < 6 implies ((kslot_of(d.s, b) & #[trigger] kbit(j) != 0u8) == (
    kbit(y) & kbit(j) != 0u8)) by {
        lemma_kbit_pair(y, j);
        assert(((kslot_of(d.s, b) & kbit(j)) != 0u8) == (j == y));
    }
    lemma_kbits_eq(kslot_of(d.s, b), kbit(y));
    y
}

/// The state after exposing `x`, a later state.
pub proof fn lemma_xgrow_expose(a: AbsState, d: XDrv, x: nat, s2: KState)
    requires
        x < a.count,
        kplace(d.s, s2),
        s2.tree_count == d.s.tree_count,
    ensures
        xgrow(a, d, texpose_at(a, x), XDrv { s: s2, ..d }),
{
    let b = texpose_at(a, x);
    let d2 = XDrv { s: s2, ..d };
    lemma_texpose_at(a, x);
    lemma_kplace_all(d.s, s2);
    assert forall|t: nat| t < a.count implies #[trigger] xgrow_node(a, b, t) by {
        if t != x {
            assert(b.nodes[t] == a.nodes[t]);
        }
    }
    assert forall|i: int| 0 <= i < 6 implies #[trigger] xgrow_slot(a, d, d2, i) by {
        lemma_kplace_j(d.s, s2, i);
    }
    assert forall|i: int| #[trigger] xgrow_root(a, d, d2, i) by {}
}

/// The records of the other exposed tags after exposing `x`, when the code keeps the slots,
/// `cexposed` only grows and `root_exposed`, `many_exposed` and `unknown_exposed` only get set.
pub proof fn lemma_xexp_expose_rest(a: AbsState, d: XDrv, x: nat, s2: KState, y: nat)
    requires
        xstr(a, d),
        xexr(a, d),
        x < a.count,
        kplace(d.s, s2),
        s2.cexposed & d.s.cexposed == d.s.cexposed,
        d.s.root_exposed ==> s2.root_exposed,
        d.s.many_exposed ==> s2.many_exposed,
        d.s.unknown_exposed ==> s2.unknown_exposed,
        y < a.count,
        y != x,
        a.nodes[y].exposed,
        y != 0,
    ensures
        ({
            let b = texpose_at(a, x);
            let d2 = XDrv { s: s2, ..d };
            s2.many_exposed || (s2.unknown_exposed && !b.nodes[y].main) || xany(d2, y) || (
            s2.root_exposed && xcroot(b, d2, y)) || xcexp(b, d2, y)
        }),
{
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    let b = texpose_at(a, x);
    let d2 = XDrv { s: s2, ..d };
    lemma_texpose_at(a, x);
    lemma_xgrow_expose(a, d, x, s2);
    lemma_kplace_all(d.s, s2);
    assert(b.nodes[y] == a.nodes[y]);
    assert forall|j: int| 0 <= j < 6 && kslot(d.s, j).chosen implies d.hold[j] < a.count by {
        assert(xslot_ok(a, d, j));
    }
    assert forall|j: int|
        0 <= j < 6 && kslot(d.s, j).chosen && #[trigger] (d.s.cexposed & kbit(j)) != 0u8 implies (
        s2.cexposed & kbit(j)) != 0u8 by {
        let c = d.s.cexposed;
        let c2 = s2.cexposed;
        let bj = kbit(j);
        assert(c2 & bj != 0u8) by (bit_vector)
            requires
                c2 & c == c,
                c & bj != 0u8,
        ;
    }
    assert(xany(d2, y) == xany(d, y));
    if xcroot(a, d, y) {
        lemma_xcroot_grow(a, d, b, d2, y);
    }
    if xcexp(a, d, y) {
        lemma_xcexp_grow(a, d, b, d2, y);
    }
}

/// The `cexposed` bits after an exposure that keeps the slots and only adds bits.
pub proof fn lemma_xcx_expose_rest(a: AbsState, d: XDrv, x: nat, s2: KState, j: int)
    requires
        xstr(a, d),
        xexr(a, d),
        x < a.count,
        kplace(d.s, s2),
        0 <= j < 6,
        (d.s.cexposed & kbit(j)) != 0u8,
    ensures
        kslot(s2, j).chosen && exists|y: nat| xcrep(texpose_at(a, x), XDrv { s: s2, ..d }, y, j),
{
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    let b = texpose_at(a, x);
    let d2 = XDrv { s: s2, ..d };
    lemma_xgrow_expose(a, d, x, s2);
    lemma_kplace_all(d.s, s2);
    let y = choose|y: nat| xcrep(a, d, y, j);
    assert(xslot_ok(a, d, j));
    lemma_xcrep_grow(a, d, b, d2, y, j);
}

/// Exposing tag `x` that no slot holds, with `unknown_exposed` or `many_exposed` set.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xexr_expose_flag(a: AbsState, d: XDrv, s2: KState, x: nat)
    requires
        xstr(a, d),
        xexr(a, d),
        x < a.count,
        x != 0,
        !xany(d, x),
        s2 == (KState { unknown_exposed: true, ..d.s }) && !a.nodes[x].main || s2 == (KState {
            many_exposed: true,
            ..d.s
        }),
    ensures
        xexr(texpose_at(a, x), XDrv { s: s2, ..d }),
{
    reveal(xexr);
    reveal(xstr);
    let b = texpose_at(a, x);
    let d2 = XDrv { s: s2, ..d };
    lemma_texpose_at(a, x);
    assert(kplace(d.s, s2));
    assert(d.s.cexposed & d.s.cexposed == d.s.cexposed) by (bit_vector);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xslot_exp(b, d2, j) by {
        assert(xslot_exp(a, d, j));
        if kslot(d.s, j).chosen {
            assert(!xheld(d, j, x));
            assert(b.nodes[d.hold[j]] == a.nodes[d.hold[j]]);
        }
    }
    assert(xexp(b, d2)) by {
        assert(b.nodes[0nat] == a.nodes[0nat]);
        if s2.root_exposed && !b.nodes[0nat].exposed {
            let y = choose|y: nat| #[trigger] xcroot(a, d, y);
            lemma_xgrow_expose(a, d, x, s2);
            lemma_xcroot_grow(a, d, b, d2, y);
        }
        assert forall|y: nat|
            #![trigger b.nodes[y].exposed]
            y < b.count && b.nodes[y].exposed && y != 0 implies s2.many_exposed || (
            s2.unknown_exposed && !b.nodes[y].main) || xany(d2, y) || (s2.root_exposed && xcroot(
                b, d2, y)) || xcexp(b, d2, y) by {
            if y != x {
                lemma_xexp_expose_rest(a, d, x, s2, y);
            }
        }
        assert forall|j: int|
            0 <= j < 6 && #[trigger] (s2.cexposed & kbit(j)) != 0u8 implies kslot(s2, j).chosen
            && exists|y: nat| xcrep(b, d2, y, j) by {
            lemma_xcx_expose_rest(a, d, x, s2, j);
        }
    }
}

/// Exposing the root.
pub proof fn lemma_xexr_expose_root(a: AbsState, d: XDrv)
    requires
        xstr(a, d),
        xexr(a, d),
    ensures
        xexr(texpose_at(a, 0), XDrv { s: KState { root_exposed: true, ..d.s }, ..d }),
{
    reveal(xexr);
    reveal(xstr);
    let b = texpose_at(a, 0);
    let s2 = KState { root_exposed: true, ..d.s };
    let d2 = XDrv { s: s2, ..d };
    lemma_texpose_at(a, 0);
    assert(kplace(d.s, s2));
    assert(d.s.cexposed & d.s.cexposed == d.s.cexposed) by (bit_vector);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xslot_exp(b, d2, j) by {
        assert(xslot_exp(a, d, j));
        assert(xslot_ok(a, d, j));
        if kslot(d.s, j).chosen {
            assert(b.nodes[d.hold[j]] == a.nodes[d.hold[j]]);
        }
    }
    assert(xexp(b, d2)) by {
        assert forall|y: nat|
            #![trigger b.nodes[y].exposed]
            y < b.count && b.nodes[y].exposed && y != 0 implies s2.many_exposed || (
            s2.unknown_exposed && !b.nodes[y].main) || xany(d2, y) || (s2.root_exposed && xcroot(
                b, d2, y)) || xcexp(b, d2, y) by {
            lemma_xexp_expose_rest(a, d, 0, s2, y);
        }
        assert forall|j: int|
            0 <= j < 6 && #[trigger] (s2.cexposed & kbit(j)) != 0u8 implies kslot(s2, j).chosen
            && exists|y: nat| xcrep(b, d2, y, j) by {
            lemma_xcx_expose_rest(a, d, 0, s2, j);
        }
    }
}

/// Exposing a slot's own reference.
pub proof fn lemma_xexr_expose_slot(a: AbsState, d: XDrv, e: nat)
    requires
        xstr(a, d),
        xexr(a, d),
        e < a.count,
        0x40u8 <= d.tags[e as int] < 0x80u8,
    ensures
        xexr(texpose_at(a, e), XDrv { s: kexpose_slots(d.s, kbelow(d.tags[e as int])), ..d }),
{
    let i = lemma_xslot_of_tag(a, d, e);
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    let bb = kbelow(d.tags[e as int]);
    let b = texpose_at(a, e);
    let s2 = kexpose_slots(d.s, bb);
    let d2 = XDrv { s: s2, ..d };
    assert(xtag_ok(a, d, e));
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xslot_exp(b, d2, j) by {
        assert(xslot_ok(a, d, j));
        assert(xslot_exp(a, d, j));
        lemma_xexp_slot_j(a, d, e, i, j);
    }
    lemma_xexp_expose_slot(a, d, e, i);
    reveal(xexr);
}

/// The exposed tags after exposing a slot's own reference.
pub proof fn lemma_xexp_expose_slot(a: AbsState, d: XDrv, e: nat, i: int)
    requires
        xstr(a, d),
        xexr(a, d),
        e < a.count,
        0x40u8 <= d.tags[e as int] < 0x80u8,
        0 <= i < 6,
        kslot(d.s, i).chosen,
        d.hold[i] == e,
    ensures
        xexp(texpose_at(a, e), XDrv { s: kexpose_slots(d.s, kbelow(d.tags[e as int])), ..d }),
{
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    let bb = kbelow(d.tags[e as int]);
    let b = texpose_at(a, e);
    let s2 = kexpose_slots(d.s, bb);
    let d2 = XDrv { s: s2, ..d };
    lemma_texpose_at(a, e);
    lemma_kexpose_slots_kplace(d.s, bb);
    lemma_kplace_all(d.s, s2);
    assert(xtag_ok(a, d, e));
    assert(xheld(d2, i, e));
    assert(xslot_ok(a, d, i));
    assert(e != 0);
    assert(b.nodes[0nat] == a.nodes[0nat]);
    assert(s2.cexposed == d.s.cexposed);
    assert(d.s.cexposed & d.s.cexposed == d.s.cexposed) by (bit_vector);
    if s2.root_exposed && !b.nodes[0nat].exposed {
        let y = choose|y: nat| #[trigger] xcroot(a, d, y);
        lemma_xgrow_expose(a, d, e, s2);
        lemma_xcroot_grow(a, d, b, d2, y);
    }
    assert forall|y: nat|
        #![trigger b.nodes[y].exposed]
        y < b.count && b.nodes[y].exposed && y != 0 implies s2.many_exposed || (s2.unknown_exposed
        && !b.nodes[y].main) || xany(d2, y) || (s2.root_exposed && xcroot(b, d2, y)) || xcexp(b,
        d2, y) by {
        if y != e {
            lemma_xexp_expose_rest(a, d, e, s2, y);
        }
    }
    assert forall|j: int|
        0 <= j < 6 && #[trigger] (s2.cexposed & kbit(j)) != 0u8 implies kslot(s2, j).chosen
        && exists|y: nat| xcrep(b, d2, y, j) by {
        lemma_xcx_expose_rest(a, d, e, s2, j);
    }
}

/// One slot after exposing a slot's own reference.
pub proof fn lemma_xexp_slot_j(a: AbsState, d: XDrv, e: nat, i: int, j: int)
    requires
        e < a.count,
        0 <= i < 6,
        0 <= j < 6,
        xslot_exp(a, d, j),
        kslot(d.s, j).chosen ==> d.hold[j] < a.count,
        kslot(d.s, i).chosen,
        kslot(d.s, i).anc == kbelow(d.tags[e as int]),
        d.hold[i] == e,
        forall|j: int| 0 <= j < 6 && #[trigger] xheld(d, j, e) ==> j == i,
        forall|j: int|
            0 <= j < 6 && #[trigger] kslot(d.s, j).chosen && kslot(d.s, j).anc == kbelow(
                d.tags[e as int]) ==> d.hold[j] == e,
    ensures
        xslot_exp(texpose_at(a, e), XDrv { s: kexpose_slots(d.s, kbelow(d.tags[e as int])), ..d }, j),
{
    let bb = kbelow(d.tags[e as int]);
    let b = texpose_at(a, e);
    let s2 = kexpose_slots(d.s, bb);
    lemma_texpose_at(a, e);
    assert(kslot(s2, j) == kexpose_slot(kslot(d.s, j), bb));
    if kslot(d.s, j).chosen {
        if d.hold[j] == e {
            assert(xheld(d, j, e));
            assert(j == i);
        } else {
            assert(b.nodes[d.hold[j]] == a.nodes[d.hold[j]]);
        }
    }
}

/// Exposing a `Cell` of the root before any wildcard tree: recorded as the root.
#[verifier::spinoff_prover]
pub proof fn lemma_xexr_expose_croot(a: AbsState, d: XDrv, e: nat)
    requires
        xstr(a, d),
        xexr(a, d),
        e < a.count,
        d.tags[e as int] == 0x80u8,
        d.s.tree_count == 0,
    ensures
        xexr(texpose_at(a, e), XDrv { s: KState { root_exposed: true, ..d.s }, ..d }),
{
    reveal(xexr);
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    let b = texpose_at(a, e);
    let s2 = KState { root_exposed: true, ..d.s };
    let d2 = XDrv { s: s2, ..d };
    lemma_texpose_at(a, e);
    assert(kplace(d.s, s2));
    assert(d.s.cexposed & d.s.cexposed == d.s.cexposed) by (bit_vector);
    assert(xtag_ok(a, d, e));
    lemma_main_sets(a, e, e);
    assert(kbelow(0x80u8) == 0u8 && ktree_of(d.s, 0x80u8) == 0u8) by {
        assert(0x80u8 & 63u8 == 0u8) by (bit_vector);
    }
    lemma_xheld_kind(a, d, e);
    assert(e != 0);
    // The `Cell` is below no slot, in the allocation's tree; there is no wildcard tree.
    assert(xcroot(b, d2, e)) by {
        assert forall|i: int| 0 <= i < 6 && #[trigger] kslot(d2.s, i).chosen implies !b.nodes[
            e].ancestors.contains(d2.hold[i]) by {
            lemma_kbit_nonzero(0u8, i);
        }
    }
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xslot_exp(b, d2, j) by {
        assert(xslot_exp(a, d, j));
        assert(xslot_ok(a, d, j));
        if kslot(d.s, j).chosen {
            assert(!xheld(d, j, e));
            assert(b.nodes[d.hold[j]] == a.nodes[d.hold[j]]);
        }
    }
    assert(xexp(b, d2)) by {
        assert(b.nodes[0nat] == a.nodes[0nat]);
        assert forall|y: nat|
            #![trigger b.nodes[y].exposed]
            y < b.count && b.nodes[y].exposed && y != 0 implies s2.many_exposed || (
            s2.unknown_exposed && !b.nodes[y].main) || xany(d2, y) || (s2.root_exposed && xcroot(
                b, d2, y)) || xcexp(b, d2, y) by {
            if y != e {
                lemma_xexp_expose_rest(a, d, e, s2, y);
            }
        }
        assert forall|j: int|
            0 <= j < 6 && #[trigger] (s2.cexposed & kbit(j)) != 0u8 implies kslot(s2, j).chosen
            && exists|y: nat| xcrep(b, d2, y, j) by {
            lemma_xcx_expose_rest(a, d, e, s2, j);
        }
    }
}

/// Exposing the `Cell` mark of slot `y` when no wildcard tree was created after the slot:
/// recorded in `y`'s `cexposed`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_xexr_expose_cslot(a: AbsState, d: XDrv, e: nat, y: int)
    requires
        xstr(a, d),
        xexr(a, d),
        e < a.count,
        0x80u8 < d.tags[e as int] < 0xC0u8,
        0 <= y < 6,
        kslot(d.s, y).chosen,
        kslot(d.s, y).anc == kbelow(d.tags[e as int]),
        kslot_of(d.s, kbelow(d.tags[e as int])) == kbit(y),
        a.nodes[e].ancestors.contains(d.hold[y]),
        d.hold[y] < e,
        a.nodes[e].cell,
        forall|i: int|
            0 <= i < 6 && #[trigger] kslot(d.s, i).chosen && a.nodes[e].ancestors.contains(
                d.hold[i]) ==> a.nodes[d.hold[y]].ancestors.contains(d.hold[i]),
        d.s.tree_count == 0 || kbit(y) & !d.s.tree_older[(d.s.tree_count % 14) as int] != 0u8,
    ensures
        xexr(texpose_at(a, e), XDrv { s: KState { cexposed: d.s.cexposed | kbit(y), ..d.s }, ..d }),
{
    reveal(xexr);
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    let b = texpose_at(a, e);
    let s2 = KState { cexposed: d.s.cexposed | kbit(y), ..d.s };
    let d2 = XDrv { s: s2, ..d };
    let h = d.hold[y];
    let tc = d.s.tree_count;
    lemma_texpose_at(a, e);
    assert(kplace(d.s, s2));
    let c0 = d.s.cexposed;
    let by_ = kbit(y);
    lemma_kbit_nonzero(0u8, y);
    assert((c0 | by_) & c0 == c0 && (c0 | by_) & by_ != 0u8) by (bit_vector)
        requires
            by_ != 0u8,
    ;
    lemma_xheld_kind(a, d, e);
    assert(e != 0) by {
        assert(xtag_ok(a, d, e));
    }
    // The `Cell` and its slot are on the same side of every wildcard tree's root.
    assert forall|i: int| 1 <= i <= tc implies (e < #[trigger] d.roots[i]) == (h < d.roots[i]) by {
        assert(tc <= 13);
        assert((tc % 14) as int == tc as int);
        assert(xolder_ok(a, d, tc as int, y));
        let o = d.s.tree_older[tc as int];
        assert(o & by_ == 0u8) by (bit_vector)
            requires
                by_ & !o != 0u8,
                by_ == 1u8 || by_ == 2u8 || by_ == 4u8 || by_ == 8u8 || by_ == 16u8 || by_ == 32u8,
        ;
        assert(!(h < d.roots[tc as int]));
        if i < tc {
            assert(xroots_inj(d, i, tc as int));
        }
    }
    assert(b.nodes[e].ancestors == a.nodes[e].ancestors && b.nodes[e].cell && b.nodes[e].exposed);
    assert(b.nodes[h] == a.nodes[h]);
    assert forall|i: int|
        0 <= i < 6 && #[trigger] kslot(d2.s, i).chosen && b.nodes[e].ancestors.contains(d2.hold[i])
            implies b.nodes[d2.hold[y]].ancestors.contains(d2.hold[i]) by {
        assert(kslot(d2.s, i) == kslot(d.s, i));
    }
    assert forall|i: int| 1 <= i <= d2.s.tree_count implies (e < #[trigger] d2.roots[i]) == (
    d2.hold[y] < d2.roots[i]) by {
        assert(d2.roots[i] == d.roots[i]);
    }
    assert(xcrep(b, d2, e, y));
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xslot_exp(b, d2, j) by {
        assert(xslot_exp(a, d, j));
        assert(xslot_ok(a, d, j));
        if kslot(d.s, j).chosen {
            assert(!xheld(d, j, e));
            assert(b.nodes[d.hold[j]] == a.nodes[d.hold[j]]);
        }
    }
    assert(xexp(b, d2)) by {
        assert(b.nodes[0nat] == a.nodes[0nat]);
        if s2.root_exposed && !b.nodes[0nat].exposed {
            let z = choose|z: nat| #[trigger] xcroot(a, d, z);
            lemma_xgrow_expose(a, d, e, s2);
            lemma_xcroot_grow(a, d, b, d2, z);
        }
        assert forall|z: nat|
            #![trigger b.nodes[z].exposed]
            z < b.count && b.nodes[z].exposed && z != 0 implies s2.many_exposed || (
            s2.unknown_exposed && !b.nodes[z].main) || xany(d2, z) || (s2.root_exposed && xcroot(
                b, d2, z)) || xcexp(b, d2, z) by {
            if z != e {
                lemma_xexp_expose_rest(a, d, e, s2, z);
            } else {
                assert(xcrep(b, d2, e, y));
                assert(xcexp(b, d2, e));
            }
        }
        assert forall|j: int|
            0 <= j < 6 && #[trigger] (s2.cexposed & kbit(j)) != 0u8 implies kslot(s2, j).chosen
            && exists|z: nat| xcrep(b, d2, z, j) by {
            if j == y {
                assert(xcrep(b, d2, e, y));
            } else {
                let bj = kbit(j);
                lemma_kbit_pair(y, j);
                assert(c0 & bj != 0u8) by (bit_vector)
                    requires
                        (c0 | by_) & bj != 0u8,
                        by_ & bj == 0u8,
                ;
                lemma_xcx_expose_rest(a, d, e, s2, j);
            }
        }
    }
}

/// The exposure of a tag of the tree that the code accepts keeps the exposures' relation.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xexr_expose_tag(a: AbsState, d: XDrv, e: nat)
    requires
        xstr(a, d),
        xexr(a, d),
        e < a.count,
        kexpose(d.s, d.tags[e as int], true).0,
    ensures
        xexr(texpose_at(a, e), XDrv { s: kexpose(d.s, d.tags[e as int], true).1, ..d }),
{
    hide(kcell_mark_first);
    hide(kslot_of);
    hide(kexpose);
    let c = d.tags[e as int];
    let s2 = kexpose(d.s, c, true).1;
    lemma_xstr_get(a, d);
    assert(xtag_ok(a, d, e));
    if c == WATCHED_UNKNOWN_TAG {
        lemma_kexpose_case_unknown(d.s, c);
        lemma_xunknown_unheld(a, d, e);
        lemma_main_sets(a, e, e);
        assert(!a.nodes[e].main) by {
            lemma_xstr_get(a, d);
        }
        lemma_xexr_expose_flag(a, d, s2, e);
    } else if c == 0 {
        assert(e == 0);
        lemma_kexpose_case_root(d.s);
        lemma_xexr_expose_root(a, d);
    } else if 0x40u8 <= c < 0x80u8 {
        lemma_kexpose_case_slot(d.s, c);
        lemma_xexr_expose_slot(a, d, e);
    } else if 0x80u8 <= c < 0xC0u8 && kcell_mark_first(d.s, c) {
        lemma_kexpose_case_cell(d.s, c);
        if c == 0x80u8 {
            // No slot has the root's ancestors: the first case needs no tree.
            assert(d.s.tree_count == 0) by {
                reveal(kcell_mark_first);
                lemma_kslot_of_zero(a, d);
                assert(0x80u8 & 63u8 == 0u8) by (bit_vector);
                let o = d.s.tree_older[(d.s.tree_count % 14) as int];
                assert(0u8 & !o == 0u8) by (bit_vector);
            }
            lemma_xexr_expose_croot(a, d, e);
        } else {
            let y = lemma_xslot_of_cell(a, d, e);
            assert(d.s.tree_count == 0 || kbit(y) & !d.s.tree_older[(d.s.tree_count % 14) as int]
                != 0u8) by {
                reveal(kcell_mark_first);
                assert(kbelow(c) == c & 63u8);
            }
            assert(s2 == KState { cexposed: d.s.cexposed | kbit(y), ..d.s });
            lemma_xexr_expose_cslot(a, d, e, y);
        }
    } else {
        lemma_kexpose_case_other(d.s, c);
        lemma_xheld_kind(a, d, e);
        assert(e != 0);
        lemma_xexr_expose_flag(a, d, s2, e);
    }
}

/// An exposure the code accepts keeps the relation.
#[verifier::spinoff_prover]
pub proof fn lemma_xrel_expose(a: AbsState, d: XDrv, p: TPtr)
    requires
        xrel(a, d),
        kexpose(d.s, xtag(d, p), true).0,
    ensures
        tree_expose(a, p) is Ok,
        xrel(tree_expose(a, p)->Ok_0, XDrv { s: kexpose(d.s, xtag(d, p), true).1, ..d }),
{
    hide(kcell_mark_first);
    hide(kslot_of);
    hide(kexpose);
    lemma_xstr_get(a, d);
    let tag = xtag(d, p);
    let s2 = kexpose(d.s, tag, true).1;
    let d2 = XDrv { s: s2, ..d };
    lemma_expose_ti_step(a, p);
    lemma_root_step(a, TEv::Expose(p));
    let b = tree_expose(a, p)->Ok_0;
    lemma_kexpose_kplace(d.s, tag);
    match p {
        TPtr::Tag(e) => {
            if e < a.count {
                assert(b == texpose_at(a, e));
                lemma_texpose_at(a, e);
                lemma_xstr_place(a, d, b, s2);
                lemma_xexr_expose_tag(a, d, e);
            } else {
                assert(tag == WATCHED_UNKNOWN_TAG);
                lemma_kexpose_case_unknown(d.s, tag);
                lemma_xexr_unknown(a, d);
                lemma_xstr_place(a, d, b, s2);
            }
        },
        TPtr::Int => {
            lemma_kexpose_case_none(d.s, tag);
            assert(b == a);
            assert(s2 == d.s);
        },
        TPtr::Unknown => {
            lemma_kexpose_case_unknown(d.s, tag);
            lemma_xexr_unknown(a, d);
            lemma_xstr_place(a, d, b, s2);
        },
    }
}

/// No filled slot has the root's (empty) ancestors.
pub proof fn lemma_kslot_of_zero(a: AbsState, d: XDrv)
    requires
        xstr(a, d),
    ensures
        kslot_of(d.s, 0u8) == 0u8,
{
    lemma_xstr_get(a, d);
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(d.s, j).chosen implies kslot(d.s, j).anc
        != 0u8 by {
        assert(xanc_ok(a, d, j, j));
        assert(xslot_ok(a, d, j));
        reveal(ti);
        assert(a.nodes[d.hold[j]].ancestors.contains(d.hold[j]));
        lemma_kbit_nonzero(kslot(d.s, j).anc, j);
    }
    assert(kslot(d.s, 0) == d.s.w && kslot(d.s, 1) == d.s.t && kslot(d.s, 2) == d.s.e1);
    assert(kslot(d.s, 3) == d.s.e2 && kslot(d.s, 4) == d.s.e3 && kslot(d.s, 5) == d.s.e4);
    lemma_m6_bit6(d.s.w.chosen && d.s.w.anc == 0u8, d.s.t.chosen && d.s.t.anc == 0u8,
        d.s.e1.chosen && d.s.e1.anc == 0u8, d.s.e2.chosen && d.s.e2.anc == 0u8, d.s.e3.chosen
        && d.s.e3.anc == 0u8, d.s.e4.chosen && d.s.e4.anc == 0u8);
}

/// Exposing a pointer the tree does not know.
pub proof fn lemma_xexr_unknown(a: AbsState, d: XDrv)
    requires
        xstr(a, d),
        xexr(a, d),
    ensures
        xexr(AbsState { unknown_exposed: true, ..a }, XDrv { s: KState { unknown_exposed: true, ..d.s }, ..d }),
        tplace(a, AbsState { unknown_exposed: true, ..a }),
{
    reveal(xexr);
    let b = AbsState { unknown_exposed: true, ..a };
    let d2 = XDrv { s: KState { unknown_exposed: true, ..d.s }, ..d };
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xslot_exp(b, d2, j) by {
        assert(xslot_exp(a, d, j));
    }
    assert(xexp(b, d2)) by {
        lemma_xexr_get(a, d);
        lemma_xstr_get(a, d);
        assert(xexp(a, d));
        let s2 = d2.s;
        assert(xgrow(a, d, b, d2)) by {
            assert forall|t: nat| t < a.count implies #[trigger] xgrow_node(a, b, t) by {}
            assert forall|i: int| 0 <= i < 6 implies #[trigger] xgrow_slot(a, d, d2, i) by {
                assert(kslot(d2.s, i) == kslot(d.s, i));
            }
            assert forall|i: int| #[trigger] xgrow_root(a, d, d2, i) by {}
        }
        assert forall|j: int| 0 <= j < 6 && kslot(d.s, j).chosen implies d.hold[j] < a.count by {
            assert(xslot_ok(a, d, j));
        }
        if d2.s.root_exposed && !b.nodes[0nat].exposed {
            let y = choose|y: nat| #[trigger] xcroot(a, d, y);
            lemma_xcroot_grow(a, d, b, d2, y);
        }
        assert forall|y: nat|
            #![trigger b.nodes[y].exposed]
            y < b.count && b.nodes[y].exposed && y != 0 implies d2.s.many_exposed || (
            d2.s.unknown_exposed && !b.nodes[y].main) || xany(d2, y) || (d2.s.root_exposed
            && xcroot(b, d2, y)) || xcexp(b, d2, y) by {
            if xcroot(a, d, y) {
                lemma_xcroot_grow(a, d, b, d2, y);
            }
            if xcexp(a, d, y) {
                lemma_xcexp_grow(a, d, b, d2, y);
            }
            if xany(d, y) {
                assert(xany(d2, y));
            }
        }
        assert forall|j: int|
            0 <= j < 6 && #[trigger] (d2.s.cexposed & kbit(j)) != 0u8 implies kslot(d2.s,
            j).chosen && exists|y: nat| xcrep(b, d2, y, j) by {
            let y = choose|y: nat| xcrep(a, d, y, j);
            assert(xslot_ok(a, d, j));
            lemma_xcrep_grow(a, d, b, d2, y, j);
        }
    }
}

// =============================================================================================
// Retags
// =============================================================================================

/// Slot `x` before and `y` after a retag that fills it if `pick`.
pub open spec fn xfill_ok(x: WatchedSlot, y: WatchedSlot, pick: bool, anc: u8, tree: u8) -> bool {
    if pick {
        &&& !x.chosen
        &&& y.chosen
        &&& y.anc == anc
        &&& y.tree == tree
        &&& !y.exposed
    } else {
        y == x
    }
}

/// The `cell` and `cexposed` bits of slot `j` after a retag that fills `picked` with tag `n`: a
/// filled slot's `cell` bit says whether `n` is a `Cell` (never in `W` or `T`), and its
/// `cexposed` bit is cleared; the other slots keep theirs.
pub open spec fn xcell_ok(d: XDrv, d2: XDrv, b: AbsState, n: nat, picked: u8, j: int) -> bool {
    &&& (d2.s.cell & kbit(j) != 0u8) == (if picked & kbit(j) != 0u8 {
        b.nodes[n].cell
    } else {
        d.s.cell & kbit(j) != 0u8
    })
    &&& (d2.s.cexposed & kbit(j) != 0u8) == (picked & kbit(j) == 0u8 && d.s.cexposed & kbit(j)
        != 0u8)
    &&& j < 2 && picked & kbit(j) != 0u8 ==> !b.nodes[n].cell
}

/// A retag that creates tag `n = a.count` of the tree and may fill one slot (`picked`) and
/// create a wildcard tree (`grow`): what the structure needs of it. `below` are the slots above
/// the new tag, `tree` its tree, `c2` its code tag.
pub open spec fn xfresh_base(a: AbsState, d: XDrv, b: AbsState, d2: XDrv, below: u8,
    picked: u8, tree: u8, grow: bool, c2: u8) -> bool {
    let n = a.count;
    let s = d.s;
    let s2 = d2.s;
    let tc = s.tree_count;
    &&& b.count == n + 1
    &&& b.unknown_exposed == a.unknown_exposed
    &&& forall|t: nat| t < n ==> #[trigger] b.nodes[t] == a.nodes[t]
    &&& picked != 0u8 ==> c2 == (0x40u8 | (below | picked))
    &&& forall|j: int| 0 <= j < 6 ==> #[trigger] xcell_ok(d, d2, b, n, picked, j)
    &&& !b.nodes[n].exposed
    &&& below < 64
    &&& picked < 64
    &&& forall|j: int|
        0 <= j < 6 ==> ((#[trigger] (below & kbit(j)) != 0u8) == (kslot(s, j).chosen
            && b.nodes[n].ancestors.contains(d.hold[j])))
    &&& forall|i: int, j: int|
        0 <= i < 6 && 0 <= j < 6 && #[trigger] (picked & kbit(i)) != 0u8 && #[trigger] (picked
            & kbit(j)) != 0u8 ==> i == j
    &&& forall|j: int|
        #![trigger kslot(s2, j)]
        0 <= j < 6 ==> xfill_ok(kslot(s, j), kslot(s2, j), picked & kbit(j) != 0u8, below
            | picked, tree)
    &&& d2.tags == d.tags.push(c2)
    &&& d2.hold.len() == 6
    &&& forall|j: int|
        0 <= j < 6 ==> #[trigger] d2.hold[j] == (if picked & kbit(j) != 0u8 {
            n
        } else {
            d.hold[j]
        })
    &&& s2.tree_count == (if grow { (tc + 1) as u8 } else { tc })
    &&& s2.tree_older == (if grow { s.tree_older.update(tc + 1, kchosen(s)) } else { s.tree_older })
    &&& d2.roots == (if grow { d.roots.update(tc + 1, n) } else { d.roots })
    &&& grow ==> tc < 13 && tree == tc + 1 && !b.nodes[n].main && !b.nodes[n].cell && forall|u: nat|
        #[trigger] b.nodes[n].ancestors.contains(u) ==> u == n
    &&& s2.root_exposed == s.root_exposed && s2.unknown_exposed == s.unknown_exposed
    &&& s2.many_exposed == s.many_exposed
    &&& picked != 0u8 ==> xnew_tree_ok(b, d2, n, tree)
    &&& tree <= 13
}

/// The new tag's tree.
pub open spec fn xnew_tree_ok(b: AbsState, d2: XDrv, n: nat, tree: u8) -> bool {
    &&& (tree == 0) == b.nodes[n].main
    &&& tree != 0 ==> 1 <= tree <= d2.s.tree_count && b.nodes[n].ancestors.contains(
        d2.roots[tree as int])
}

/// A retag that creates a tag of the tree, not a `Cell` or a `Cell` a slot holds, whose code
/// tag is what `knb_tag` gives a fresh tag.
pub open spec fn xfresh(a: AbsState, d: XDrv, b: AbsState, d2: XDrv, below: u8, picked: u8,
    tree: u8, grow: bool, c2: u8) -> bool {
    &&& xfresh_base(a, d, b, d2, below, picked, tree, grow, c2)
    &&& b.nodes[a.count].cell ==> picked != 0u8
    &&& xnew_tree_ok(b, d2, a.count, tree)
    &&& c2 == (if picked != 0u8 {
        0x40u8 | (below | picked)
    } else if below != 0u8 {
        below
    } else {
        (0xC0u8 + tree) as u8
    })
}

/// The lowest slot of a nonempty `below`, whose tree `kslot_tree` returns.
pub proof fn lemma_kslot_tree_k(s: KState, below: u8) -> (k: int)
    requires
        below != 0u8,
        below < 64,
    ensures
        0 <= k < 6,
        below & kbit(k) != 0u8,
        kslot_tree(s, below) == kslot(s, k).tree,
{
    assert(below & 1u8 != 0u8 || below & 2u8 != 0u8 || below & 4u8 != 0u8 || below & 8u8 != 0u8
        || below & 16u8 != 0u8 || below & 32u8 != 0u8) by (bit_vector)
        requires
            below != 0u8,
            below < 64,
    ;
    if below & 1u8 != 0u8 {
        0
    } else if below & 2u8 != 0u8 {
        1
    } else if below & 4u8 != 0u8 {
        2
    } else if below & 8u8 != 0u8 {
        3
    } else if below & 16u8 != 0u8 {
        4
    } else {
        5
    }
}

/// `kslot_tree` reads only the slots of `below`.
pub proof fn lemma_kslot_tree_same(s: KState, s2: KState, below: u8)
    requires
        below != 0u8,
        below < 64,
        forall|j: int|
            0 <= j < 6 && #[trigger] (below & kbit(j)) != 0u8 ==> kslot(s2, j).tree == kslot(s,
                j).tree,
    ensures
        kslot_tree(s2, below) == kslot_tree(s, below),
{
    assert(below & 1u8 == 0u8 && below & 2u8 == 0u8 && below & 4u8 == 0u8 && below & 8u8 == 0u8
        && below & 16u8 == 0u8 ==> below & 32u8 != 0u8) by (bit_vector)
        requires
            below != 0u8,
            below < 64,
    ;
    assert((below & kbit(0)) != 0u8 ==> kslot(s2, 0).tree == kslot(s, 0).tree);
    assert((below & kbit(1)) != 0u8 ==> kslot(s2, 1).tree == kslot(s, 1).tree);
    assert((below & kbit(2)) != 0u8 ==> kslot(s2, 2).tree == kslot(s, 2).tree);
    assert((below & kbit(3)) != 0u8 ==> kslot(s2, 3).tree == kslot(s, 3).tree);
    assert((below & kbit(4)) != 0u8 ==> kslot(s2, 4).tree == kslot(s, 4).tree);
    assert((below & kbit(5)) != 0u8 ==> kslot(s2, 5).tree == kslot(s, 5).tree);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
    assert(kslot(s2, 0) == s2.w && kslot(s2, 1) == s2.t && kslot(s2, 2) == s2.e1 && kslot(s2, 3)
        == s2.e2 && kslot(s2, 4) == s2.e3 && kslot(s2, 5) == s2.e4);
    assert(kslot(s, 0) == s.w && kslot(s, 1) == s.t && kslot(s, 2) == s.e1 && kslot(s, 3) == s.e2
        && kslot(s, 4) == s.e3 && kslot(s, 5) == s.e4);
}

/// A nonzero mask below 64 has a set bit.
pub proof fn lemma_kbit_some(x: u8) -> (j: int)
    requires
        x != 0u8,
        x < 64,
    ensures
        0 <= j < 6,
        x & kbit(j) != 0u8,
{
    assert(x & 1u8 != 0u8 || x & 2u8 != 0u8 || x & 4u8 != 0u8 || x & 8u8 != 0u8 || x & 16u8 != 0u8
        || x & 32u8 != 0u8) by (bit_vector)
        requires
            x != 0u8,
            x < 64,
    ;
    if x & 1u8 != 0u8 {
        0
    } else if x & 2u8 != 0u8 {
        1
    } else if x & 4u8 != 0u8 {
        2
    } else if x & 8u8 != 0u8 {
        3
    } else if x & 16u8 != 0u8 {
        4
    } else {
        5
    }
}

/// A mask with bit `j` set is not 0; no bit of 0 is set.
pub proof fn lemma_kbit_nonzero(x: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        x & kbit(j) != 0u8 ==> x != 0u8,
        (0u8 & kbit(j)) == 0u8,
        kbit(j) < 64,
{
    let b = kbit(j);
    assert((x & b != 0u8 ==> x != 0u8) && (0u8 & b) == 0u8 && b < 64) by (bit_vector)
        requires
            b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
    ;
}

/// The bits of `below | picked` when `picked` meets no filled slot.
pub proof fn lemma_or_bits(x: u8, y: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        ((x | y) & kbit(j) != 0u8) == ((x & kbit(j) != 0u8) || (y & kbit(j) != 0u8)),
        (x | y) < 64 || x >= 64 || y >= 64,
{
    let b = kbit(j);
    assert(((x | b) == (x | b)));
    assert(((x | y) & b != 0u8) == ((x & b != 0u8) || (y & b != 0u8)) && ((x | y) < 64 || x >= 64
        || y >= 64)) by (bit_vector)
        requires
            b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
    ;
}

/// The facts of a fresh retag, slot by slot.
pub proof fn lemma_xfresh_get(a: AbsState, d: XDrv, b: AbsState, d2: XDrv, below: u8,
    picked: u8, tree: u8, grow: bool, c2: u8, j: int)
    requires
        xfresh_base(a, d, b, d2, below, picked, tree, grow, c2),
        0 <= j < 6,
    ensures
        xfill_ok(kslot(d.s, j), kslot(d2.s, j), picked & kbit(j) != 0u8, below | picked, tree),
        d2.hold[j] == (if picked & kbit(j) != 0u8 { a.count } else { d.hold[j] }),
        (below & kbit(j) != 0u8) == (kslot(d.s, j).chosen && b.nodes[a.count].ancestors.contains(
            d.hold[j])),
        xcell_ok(d, d2, b, a.count, picked, j),
{
}

/// The slots after a fresh retag.
pub proof fn lemma_xfresh_slot(a: AbsState, d: XDrv, b: AbsState, d2: XDrv, below: u8,
    picked: u8, tree: u8, grow: bool, c2: u8, j: int)
    requires
        xstr(a, d),
        xfresh_base(a, d, b, d2, below, picked, tree, grow, c2),
        0 <= j < 6,
    ensures
        xslot_ok(b, d2, j),
{
    lemma_xstr_get(a, d);
    lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
    assert(xslot_ok(a, d, j));
    let n = a.count;
    if picked & kbit(j) != 0u8 {
        assert(root_ok(a));
        assert(d2.tags[n as int] == c2);
        lemma_or_bits(below, picked, j);
        lemma_kbit_nonzero(picked, j);
        assert(c2 == (0x40u8 | (below | picked)));
        assert(kslot(d2.s, j).chosen && kslot(d2.s, j).anc == (below | picked) && kslot(d2.s,
            j).tree == tree);
        assert(d2.hold[j] == n);
    } else {
        if kslot(d.s, j).chosen {
            let h = d.hold[j];
            assert(b.nodes[h] == a.nodes[h]);
            assert(d2.tags[h as int] == d.tags[h as int]);
            let t = kslot(d.s, j).tree;
            if t != 0 {
                assert(d2.roots[t as int] == d.roots[t as int]);
            }
        }
    }
}

/// The ancestors' bits after a fresh retag.
pub proof fn lemma_xfresh_anc(a: AbsState, d: XDrv, b: AbsState, d2: XDrv, below: u8,
    picked: u8, tree: u8, grow: bool, c2: u8, j: int, i: int)
    requires
        xstr(a, d),
        xfresh_base(a, d, b, d2, below, picked, tree, grow, c2),
        ti(b),
        0 <= j < 6,
        0 <= i < 6,
    ensures
        xanc_ok(b, d2, j, i),
{
    lemma_xstr_get(a, d);
    lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
    lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, i);
    assert(xanc_ok(a, d, j, i));
    assert(xslot_ok(a, d, j));
    assert(xslot_ok(a, d, i));
    let n = a.count;
    lemma_or_bits(below, picked, i);
    if picked & kbit(j) != 0u8 {
        if picked & kbit(i) != 0u8 {
            assert(i == j);
            reveal(ti);
            assert(b.nodes[n].ancestors.contains(n));
        } else {
        }
    } else if kslot(d.s, j).chosen {
        let h = d.hold[j];
        assert(b.nodes[h] == a.nodes[h]);
        if picked & kbit(i) != 0u8 {
            reveal(ti);
            if b.nodes[h].ancestors.contains(n) {
                assert(n <= h);
            }
        }
    }
}

/// Distinct tags, roots and `tree_older` after a fresh retag.
pub proof fn lemma_xfresh_rest(a: AbsState, d: XDrv, b: AbsState, d2: XDrv, below: u8,
    picked: u8, tree: u8, grow: bool, c2: u8)
    requires
        xstr(a, d),
        xfresh_base(a, d, b, d2, below, picked, tree, grow, c2),
    ensures
        forall|i: int, j: int| 0 <= i < 6 && 0 <= j < 6 ==> #[trigger] xinj(d2, i, j),
        forall|i: int| 1 <= i <= 13 ==> #[trigger] xroot_ok(b, d2, i),
        forall|i: int, j: int| 1 <= i <= 13 && 0 <= j < 6 ==> #[trigger] xolder_ok(b, d2, i, j),
        forall|i: int, i2: int| 1 <= i <= 13 && 1 <= i2 <= 13 ==> #[trigger] xroots_inj(d2, i, i2),
{
    lemma_xstr_get(a, d);
    let n = a.count;
    let tc = d.s.tree_count;
    assert forall|i: int, i2: int| 1 <= i <= 13 && 1 <= i2 <= 13 implies #[trigger] xroots_inj(d2,
        i, i2) by {
        assert(xroots_inj(d, i, i2));
        assert(xroot_ok(a, d, i));
        assert(xroot_ok(a, d, i2));
    }
    assert forall|i: int, j: int| 0 <= i < 6 && 0 <= j < 6 implies #[trigger] xinj(d2, i, j) by {
        lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, i);
        lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
        assert(xinj(d, i, j));
        assert(xslot_ok(a, d, i));
        assert(xslot_ok(a, d, j));
    }
    assert forall|i: int| 1 <= i <= 13 implies #[trigger] xroot_ok(b, d2, i) by {
        assert(xroot_ok(a, d, i));
        if 1 <= i <= tc {
            assert(d2.roots[i] == d.roots[i]);
            assert(b.nodes[d.roots[i]] == a.nodes[d.roots[i]]);
        }
    }
    assert forall|i: int, j: int| 1 <= i <= 13 && 0 <= j < 6 implies #[trigger] xolder_ok(b, d2,
        i, j) by {
        lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
        assert(xolder_ok(a, d, i, j));
        assert(xslot_ok(a, d, j));
        assert(xroot_ok(a, d, i));
        if grow && i == tc + 1 {
            lemma_kmasks_j(d.s, j);
        } else if 1 <= i <= tc {
            assert(d2.roots[i] == d.roots[i]);
            assert(d2.s.tree_older[i] == d.s.tree_older[i]);
        }
    }
}

/// An old tag's code tag after a fresh retag.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_xfresh_tag_old(a: AbsState, d: XDrv, b: AbsState, d2: XDrv, below: u8,
    picked: u8, tree: u8, grow: bool, c2: u8, e: nat)
    requires
        xstr(a, d),
        xfresh_base(a, d, b, d2, below, picked, tree, grow, c2),
        ti(b),
        e < a.count,
    ensures
        xtag_ok(b, d2, e),
{
    lemma_xstr_get(a, d);
    let n = a.count;
    let c = d.tags[e as int];
    assert(xtag_ok(a, d, e));
    assert(d2.tags[e as int] == c);
    assert(b.nodes[e] == a.nodes[e]);
    assert(eff(b, e) == eff(a, e));
    let x = eff(a, e);
    lemma_main_sets(a, e, e);
    assert(b.nodes[x] == a.nodes[x]);
    assert(!b.nodes[x].ancestors.contains(n)) by {
        reveal(ti);
    }
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot(d2.s, j).chosen ==> (kslot(d2.s,
        j).chosen == kslot(d.s, j).chosen && d2.hold[j] == d.hold[j]) || (d2.hold[j] == n
        && picked & kbit(j) != 0u8) by {
        lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
    }
    assert(!b.nodes[e].ancestors.contains(n)) by {
        reveal(ti);
    }
    if c <= 0xCDu8 {
        let bc = kbelow(c);
        assert forall|j: int| 0 <= j < 6 implies ((#[trigger] (bc & kbit(j)) != 0u8) == (kslot(
            d2.s, j).chosen && b.nodes[e].ancestors.contains(d2.hold[j]))) by {
            lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
        }
        assert forall|j: int| 0 <= j < 6 && #[trigger] (bc & kbit(j)) != 0u8 implies kslot(d2.s,
            j).tree == kslot(d.s, j).tree by {
            lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
        }
        lemma_kbelow_lt(c);
        if c < 0xC0u8 && bc != 0u8 {
            lemma_kslot_tree_same(d.s, d2.s, bc);
        }
        assert(ktree_of(d2.s, c) == ktree_of(d.s, c));
        let t = ktree_of(d.s, c);
        if t != 0 {
            assert(d2.roots[t as int] == d.roots[t as int]);
        }
        if 0x40u8 <= c < 0xC0u8 && c != 0x80u8 {
            // The slot the tag names keeps its tag.
            lemma_kslot_of_has(d.s, bc);
            let i: int = if d.s.w.chosen && d.s.w.anc == bc {
                0
            } else if d.s.t.chosen && d.s.t.anc == bc {
                1
            } else if d.s.e1.chosen && d.s.e1.anc == bc {
                2
            } else if d.s.e2.chosen && d.s.e2.anc == bc {
                3
            } else if d.s.e3.chosen && d.s.e3.anc == bc {
                4
            } else {
                5
            };
            lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, i);
            assert(kslot(d2.s, i) == kslot(d.s, i));
            lemma_kslot_of_has(d2.s, bc);
            assert(kslot(d2.s, i).chosen && kslot(d2.s, i).anc == bc);
        }
        if 0x40u8 <= c < 0x80u8 {
            let i = lemma_xslot_of_tag(a, d, e);
            lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, i);
            assert(kslot(d2.s, i) == kslot(d.s, i));
            assert forall|j: int|
                0 <= j < 6 && #[trigger] kslot(d2.s, j).chosen && kslot(d2.s, j).anc == bc implies d2.hold[j]
                == e by {
                lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
                if picked & kbit(j) != 0u8 {
                    lemma_or_bits(below, picked, j);
                    assert(kslot(d.s, j).chosen == false);
                    assert(xanc_ok(a, d, i, j));
                    assert(bc & kbit(j) == 0u8);
                }
            }
        }
        if (c < 0x40u8 && c != 0) || c >= 0xC0u8 {
            assert(!xany(d2, x) && !xany(d2, e)) by {
                assert forall|j: int| 0 <= j < 6 implies !#[trigger] xheld(d2, j, x) && !xheld(d2,
                    j, e) by {
                    lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
                }
            }
        }
    }
}

/// The new tag's code tag after a fresh retag.
pub proof fn lemma_xfresh_tag_new(a: AbsState, d: XDrv, b: AbsState, d2: XDrv, below: u8,
    picked: u8, tree: u8, grow: bool, c2: u8)
    requires
        xstr(a, d),
        xfresh(a, d, b, d2, below, picked, tree, grow, c2),
        ti(b),
    ensures
        xtag_ok(b, d2, a.count),
{
    lemma_xstr_get(a, d);
    let n = a.count;
    assert(d2.tags[n as int] == c2);
    assert(root_ok(a));
    // A `Cell` a slot holds acts through its alias, in the same tree, below the same roots.
    let x = eff(b, n);
    lemma_main_sets(b, n, n);
    assert forall|t: int| 1 <= t <= d2.s.tree_count && #[trigger] b.nodes[n].ancestors.contains(
        d2.roots[t]) implies b.nodes[x].ancestors.contains(d2.roots[t]) by {
        if t <= d.s.tree_count {
            assert(xroot_ok(a, d, t));
            assert(d2.roots[t] == d.roots[t]);
            assert(b.nodes[d.roots[t]] == a.nodes[d.roots[t]]);
        } else {
            assert(d2.roots[t] == n);
        }
        lemma_main_sets(b, n, d2.roots[t]);
    }
    let anc = below | picked;
    assert(anc < 64) by {
        lemma_or_bits(below, picked, 0);
    }
    // The slots above the new tag.
    assert forall|j: int| 0 <= j < 6 implies ((#[trigger] (anc & kbit(j)) != 0u8) == (kslot(
        d2.s, j).chosen && b.nodes[n].ancestors.contains(d2.hold[j]))) by {
        lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
        lemma_or_bits(below, picked, j);
        assert(xslot_ok(a, d, j));
        if picked & kbit(j) != 0u8 {
            reveal(ti);
            assert(b.nodes[n].ancestors.contains(n));
        }
    }
    // A slot of `anc` gives the tree.
    assert forall|j: int| 0 <= j < 6 && #[trigger] (anc & kbit(j)) != 0u8 implies (kslot(d2.s,
        j).tree == 0) == b.nodes[n].main && (kslot(d2.s, j).tree != 0 ==> 1 <= kslot(d2.s,
        j).tree <= d2.s.tree_count && b.nodes[n].ancestors.contains(d2.roots[kslot(d2.s,
        j).tree as int])) by {
        lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
        lemma_or_bits(below, picked, j);
        if picked & kbit(j) == 0u8 {
            assert(xslot_ok(a, d, j));
            let h = d.hold[j];
            assert(b.nodes[h] == a.nodes[h]);
            assert(b.nodes[n].ancestors.contains(h));
            lemma_ti_pair(b, n, h);
            let t = kslot(d.s, j).tree;
            if t != 0 {
                assert(d2.roots[t as int] == d.roots[t as int]);
                assert(b.nodes[h].ancestors.contains(d.roots[t as int]));
            }
        }
    }
    if picked != 0u8 {
        lemma_kbelow_bits(anc);
        assert(kbelow(c2) == anc);
        assert(anc != 0u8 && c2 & 63u8 == anc && c2 < 0xC0u8) by (bit_vector)
            requires
                anc == below | picked,
                picked != 0u8,
                c2 == 0x40u8 | anc,
                anc < 64,
        ;
        let k = lemma_kslot_tree_k(d2.s, anc);
        assert(ktree_of(d2.s, c2) == kslot(d2.s, k).tree);
        // The slot the retag fills.
        let jp = lemma_kbit_some(picked);
        lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, jp);
        lemma_kslot_of_has(d2.s, anc);
        assert(kslot(d2.s, jp).chosen && kslot(d2.s, jp).anc == anc);
        assert forall|j: int|
            0 <= j < 6 && #[trigger] kslot(d2.s, j).chosen && kslot(d2.s, j).anc == anc implies d2.hold[j]
            == n by {
            lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
            if picked & kbit(j) == 0u8 {
                assert(xanc_ok(a, d, j, jp));
                lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, jp);
                lemma_or_bits(below, picked, jp);
                assert(anc & kbit(jp) != 0u8);
            }
        }
    } else if below != 0u8 {
        lemma_kbelow_bits(below);
        let k = lemma_kslot_tree_k(d2.s, below);
        assert(below & !0u8 == below) by (bit_vector);
        assert(anc == below) by (bit_vector)
            requires
                anc == below | picked,
                picked == 0u8,
        ;
        assert(!xany(d2, n)) by {
            assert forall|j: int| 0 <= j < 6 implies !#[trigger] xheld(d2, j, n) by {
                lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
                lemma_kbit_nonzero(picked, j);
                assert(xslot_ok(a, d, j));
            }
        }
        assert(x == n);
    } else {
        assert(anc == 0u8) by (bit_vector)
            requires
                anc == below | picked,
                picked == 0u8,
                below == 0u8,
        ;
        assert(c2 >= 0xC0u8 && c2 <= 0xCDu8);
        assert(kbelow(c2) == 0u8);
        assert(ktree_of(d2.s, c2) == tree);
        assert forall|j: int| 0 <= j < 6 implies ((#[trigger] (kbelow(c2) & kbit(j))) != 0u8) == (
        kslot(d2.s, j).chosen && b.nodes[n].ancestors.contains(d2.hold[j])) by {
            lemma_kbit_nonzero(anc, j);
        }
        assert(!xany(d2, n)) by {
            assert forall|j: int| 0 <= j < 6 implies !#[trigger] xheld(d2, j, n) by {
                lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
                lemma_kbit_nonzero(picked, j);
                assert(xslot_ok(a, d, j));
            }
        }
        assert(x == n);
    }
}

/// The state after a retag that creates a tag, a later state.
pub proof fn lemma_xgrow_fresh(a: AbsState, d: XDrv, b: AbsState, d2: XDrv, below: u8,
    picked: u8, tree: u8, grow: bool, c2: u8)
    requires
        xstr(a, d),
        xfresh_base(a, d, b, d2, below, picked, tree, grow, c2),
    ensures
        xgrow(a, d, b, d2),
{
    lemma_xstr_get(a, d);
    let n = a.count;
    let tc = d.s.tree_count;
    assert forall|t: nat| t < a.count implies #[trigger] xgrow_node(a, b, t) by {
        assert(b.nodes[t] == a.nodes[t]);
    }
    assert forall|i: int| 0 <= i < 6 implies #[trigger] xgrow_slot(a, d, d2, i) by {
        lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, i);
    }
    assert forall|i: int| #[trigger] xgrow_root(a, d, d2, i) by {
        if grow && i == tc + 1 {
            assert(d2.roots[i] == n);
        }
    }
}

/// The exposures after a fresh retag.
#[verifier::spinoff_prover]
pub proof fn lemma_xfresh_exr(a: AbsState, d: XDrv, b: AbsState, d2: XDrv, below: u8,
    picked: u8, tree: u8, grow: bool, c2: u8)
    requires
        xstr(a, d),
        xexr(a, d),
        xfresh_base(a, d, b, d2, below, picked, tree, grow, c2),
    ensures
        xexr(b, d2),
{
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    let n = a.count;
    assert(root_ok(a));
    lemma_xgrow_fresh(a, d, b, d2, below, picked, tree, grow, c2);
    reveal(ti);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xslot_exp(b, d2, j) by {
        lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
        assert(xslot_exp(a, d, j));
        assert(xslot_ok(a, d, j));
        if picked & kbit(j) == 0u8 && kslot(d.s, j).chosen {
            assert(b.nodes[d.hold[j]] == a.nodes[d.hold[j]]);
        }
    }
    assert forall|j: int| 0 <= j < 6 && kslot(d.s, j).chosen implies d.hold[j] < a.count by {
        assert(xslot_ok(a, d, j));
    }
    // The filled slots keep their `cexposed` bits.
    assert forall|j: int|
        0 <= j < 6 && kslot(d.s, j).chosen && #[trigger] (d.s.cexposed & kbit(j)) != 0u8 implies (
        d2.s.cexposed & kbit(j)) != 0u8 by {
        lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
    }
    assert(xexp(b, d2)) by {
        assert(b.nodes[0nat] == a.nodes[0nat]);
        assert(d2.s.root_exposed == d.s.root_exposed);
        if d2.s.root_exposed && !b.nodes[0nat].exposed {
            let y = choose|y: nat| #[trigger] xcroot(a, d, y);
            lemma_xcroot_grow(a, d, b, d2, y);
        }
        assert forall|y: nat|
            #![trigger b.nodes[y].exposed]
            y < b.count && b.nodes[y].exposed && y != 0 implies d2.s.many_exposed || (
            d2.s.unknown_exposed && !b.nodes[y].main) || xany(d2, y) || (d2.s.root_exposed
            && xcroot(b, d2, y)) || xcexp(b, d2, y) by {
            if y < n {
                assert(b.nodes[y] == a.nodes[y]);
                if xany(d, y) {
                    assert forall|j: int| 0 <= j < 6 && #[trigger] xheld(d, j, y) implies xheld(d2,
                        j, y) by {
                        lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
                    }
                    assert(xheld(d, 0, y) ==> xheld(d2, 0, y));
                    assert(xheld(d, 1, y) ==> xheld(d2, 1, y));
                    assert(xheld(d, 2, y) ==> xheld(d2, 2, y));
                    assert(xheld(d, 3, y) ==> xheld(d2, 3, y));
                    assert(xheld(d, 4, y) ==> xheld(d2, 4, y));
                    assert(xheld(d, 5, y) ==> xheld(d2, 5, y));
                }
                if xcroot(a, d, y) {
                    lemma_xcroot_grow(a, d, b, d2, y);
                }
                if xcexp(a, d, y) {
                    lemma_xcexp_grow(a, d, b, d2, y);
                }
            }
        }
        assert forall|j: int|
            0 <= j < 6 && #[trigger] (d2.s.cexposed & kbit(j)) != 0u8 implies kslot(d2.s,
            j).chosen && exists|y: nat| xcrep(b, d2, y, j) by {
            lemma_xfresh_get(a, d, b, d2, below, picked, tree, grow, c2, j);
            assert((d.s.cexposed & kbit(j)) != 0u8);
            let y = choose|y: nat| xcrep(a, d, y, j);
            assert(xslot_ok(a, d, j));
            lemma_xcrep_grow(a, d, b, d2, y, j);
        }
    }
    reveal(xexr);
}

/// A retag that creates a tag keeps the relation, when the new tag's code tag is right.
pub proof fn lemma_xrel_newtag(a: AbsState, d: XDrv, b: AbsState, d2: XDrv, below: u8,
    picked: u8, tree: u8, grow: bool, c2: u8)
    requires
        xrel(a, d),
        xfresh_base(a, d, b, d2, below, picked, tree, grow, c2),
        xtag_ok(b, d2, a.count),
        ti(b),
        root_ok(b),
    ensures
        xrel(b, d2),
{
    lemma_xstr_get(a, d);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] xslot_ok(b, d2, j) by {
        lemma_xfresh_slot(a, d, b, d2, below, picked, tree, grow, c2, j);
    }
    assert forall|j: int, i: int| 0 <= j < 6 && 0 <= i < 6 implies #[trigger] xanc_ok(b, d2, j,
        i) by {
        lemma_xfresh_anc(a, d, b, d2, below, picked, tree, grow, c2, j, i);
    }
    lemma_xfresh_rest(a, d, b, d2, below, picked, tree, grow, c2);
    assert forall|e: nat| e < b.count implies #[trigger] xtag_ok(b, d2, e) by {
        if e < a.count {
            lemma_xfresh_tag_old(a, d, b, d2, below, picked, tree, grow, c2, e);
        }
    }
    assert(xbasic(b, d2)) by {
        assert(d2.s.tree_older.len() == 14);
    }
    reveal(xstr);
    lemma_xfresh_exr(a, d, b, d2, below, picked, tree, grow, c2);
}

// ---------------------------------------------------------------------------------------------
// The retag's plan, in runs with wildcard trees
// ---------------------------------------------------------------------------------------------

pub open spec fn xpl(d: XDrv, p: TPtr, g: Retag, ch: u8) -> KNbPlan {
    knb_plan(d.s, xtag(d, p), true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch, true)
}

pub open spec fn xs2(d: XDrv, p: TPtr, g: Retag, ch: u8) -> KState {
    knb_state(d.s, xtag(d, p), true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, ch, true)
}

pub open spec fn xc2(d: XDrv, p: TPtr, g: Retag, ch: u8) -> u8 {
    knb_tag(d.s, xtag(d, p), true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, ch,
        true)
}

/// The state after the retag, slot by slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xnb_state(d: XDrv, p: TPtr, g: Retag, ch: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        ({
            let pl = xpl(d, p, g, ch);
            let s2 = xs2(d, p, g, ch);
            let c = pl.is_cell;
            &&& kslot(s2, j) == fill_fn(kslot(d.s, j), kpick(pl, j), pl.anc, pl.tree, g.covers
                && !c, pl.interior, g.is_shared && !c, g.is_protected && !c, g.is_strong,
                d.s.any_write)
            &&& s2.cell == (pl.picked & (if c { 0xFFu8 } else { 0u8 })) | (!pl.picked & d.s.cell)
            &&& s2.cexposed == d.s.cexposed & !pl.picked
            &&& s2.tree_count == knew_tree(d.s, pl.grow).tree_count
            &&& s2.tree_older == knew_tree(d.s, pl.grow).tree_older
            &&& s2.root_exposed == d.s.root_exposed
            &&& s2.unknown_exposed == d.s.unknown_exposed
            &&& s2.many_exposed == d.s.many_exposed
            &&& s2.exposed_values == d.s.exposed_values
            &&& s2.expose_slots == d.s.expose_slots
            &&& s2.any_write == d.s.any_write
            &&& s2.tracked_object_id == d.s.tracked_object_id
            &&& s2.tracked_offset == d.s.tracked_offset
        }),
{
    hide(knb_plan);
}

/// The retag's picks: at most one, of an empty slot, only for a fresh tag.
pub proof fn lemma_xnb_picks(d: XDrv, p: TPtr, g: Retag, ch: u8)
    ensures
        ({
            let pl = xpl(d, p, g, ch);
            &&& pl.picked < 64
            &&& pl.anc == pl.below | pl.picked
            &&& forall|j: int| 0 <= j < 6 ==> ((pl.picked & #[trigger] kbit(j) != 0u8) == kpick(pl, j))
            &&& forall|j: int| 0 <= j < 6 && #[trigger] kpick(pl, j) ==> pl.fresh && !kslot(d.s, j).chosen
            &&& forall|j: int| 0 <= j < 2 && #[trigger] kpick(pl, j) ==> pl.fresh_ref
            &&& forall|i: int, j: int| 0 <= i < 6 && 0 <= j < 6 && #[trigger] kpick(pl, i) && #[trigger] kpick(pl, j) ==> i == j
        }),
{
    let pl = xpl(d, p, g, ch);
    lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
    assert forall|j: int| 0 <= j < 6 implies ((pl.picked & #[trigger] kbit(j) != 0u8) == kpick(pl, j)) by {
        lemma_m6_kbit(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4, j);
    }
}

/// The plan of a retag from a known tag.
pub proof fn lemma_xnb_plan_known(d: XDrv, p: TPtr, g: Retag, ch: u8)
    requires
        xtag(d, p) <= 0xCDu8,
    ensures
        ({
            let pl = xpl(d, p, g, ch);
            let c = xtag(d, p);
            &&& !pl.wild && !pl.other && !pl.unknown && !pl.new_tree && !pl.tree_full && !pl.grow
            &&& pl.is_cell == new_is_cell(g)
            &&& pl.fresh
            &&& pl.fresh_ref == !new_is_cell(g)
            &&& pl.below == kbelow(c)
            &&& pl.tree == (if d.s.tree_count == 0 { 0u8 } else { ktree_of(d.s, c) })
            &&& pl.interior == g_interior(g)
        }),
{
}

/// The plan of a retag from a pointer created from an integer.
pub proof fn lemma_xnb_plan_int(d: XDrv, g: Retag, ch: u8)
    ensures
        ({
            let pl = xpl(d, TPtr::Int, g, ch);
            let ev = d.s.exposed_values;
            &&& pl.wild && !pl.other
            &&& pl.unknown == !ev
            &&& pl.is_cell == new_is_cell(g)
            &&& pl.new_tree == ev
            &&& pl.tree_full == (ev && d.s.tree_count >= 13)
            &&& pl.fresh == (ev && !new_is_cell(g) && d.s.tree_count < 13)
            &&& pl.fresh_ref == pl.fresh
            &&& pl.grow == pl.fresh
            &&& pl.below == 0u8
            &&& pl.fresh ==> pl.tree == d.s.tree_count + 1
            &&& pl.interior == g_interior(g)
        }),
{
}

/// The tag of a fresh retag, of a `Cell`, of a lost one.
pub proof fn lemma_xnb_tag(d: XDrv, p: TPtr, g: Retag, ch: u8)
    ensures
        ({
            let pl = xpl(d, p, g, ch);
            let c2 = xc2(d, p, g, ch);
            &&& pl.fresh && (pl.picked != 0u8 || !pl.is_cell) ==> c2 == (if pl.picked != 0u8 {
                0x40u8 | pl.anc
            } else if pl.below != 0u8 {
                pl.below
            } else {
                (0xC0u8 + (pl.tree % 14)) as u8
            })
            &&& !pl.other && (pl.unknown || pl.tree_full || (pl.is_cell && pl.wild)) ==> c2
                == WATCHED_UNKNOWN_TAG
            &&& !pl.other && !pl.unknown && !pl.tree_full && pl.is_cell && !pl.wild && pl.picked
                == 0u8 ==> c2 == kcell_tag(xtag(d, p))
        }),
{
}

/// A slot after the retag.
pub proof fn lemma_xnb_fill(d: XDrv, p: TPtr, g: Retag, ch: u8, j: int)
    requires
        0 <= j < 6,
        kpick(xpl(d, p, g, ch), j) ==> !kslot(d.s, j).chosen,
    ensures
        xfill_ok(kslot(d.s, j), kslot(xs2(d, p, g, ch), j), kpick(xpl(d, p, g, ch), j), xpl(d, p,
            g, ch).anc, xpl(d, p, g, ch).tree),
        kslot(xs2(d, p, g, ch), j).protected == (if kpick(xpl(d, p, g, ch), j) {
            g.is_protected && !new_is_cell(g)
        } else {
            kslot(d.s, j).protected
        }),
{
    let pl = xpl(d, p, g, ch);
    lemma_xnb_state(d, p, g, ch, j);
    assert(pl.interior == g_interior(g));
    assert(pl.is_cell == new_is_cell(g));
    if kpick(pl, j) {
        reveal(fill_fn);
    } else {
        lemma_slot_nofill(kslot(d.s, j), pl.anc, pl.tree, g.covers && !pl.is_cell, pl.interior,
            g.is_shared && !pl.is_cell, g.is_protected && !pl.is_cell, g.is_strong,
            d.s.any_write);
    }
}

/// The `cell` and `cexposed` bits after the retag.
pub proof fn lemma_xnb_cell_ok(d: XDrv, p: TPtr, g: Retag, ch: u8, d2: XDrv, b: AbsState, n: nat,
    j: int)
    requires
        0 <= j < 6,
        d2.s == xs2(d, p, g, ch),
        xpl(d, p, g, ch).picked != 0u8 ==> b.nodes[n].cell == new_is_cell(g),
    ensures
        xcell_ok(d, d2, b, n, xpl(d, p, g, ch).picked, j),
{
    let pl = xpl(d, p, g, ch);
    lemma_xnb_state(d, p, g, ch, j);
    lemma_xnb_picks(d, p, g, ch);
    let pk = pl.picked;
    let cm: u8 = if pl.is_cell { 0xFFu8 } else { 0u8 };
    let c0 = d.s.cell;
    let x0 = d.s.cexposed;
    let bj = kbit(j);
    lemma_kbit_nonzero(0u8, j);
    assert((((pk & cm) | (!pk & c0)) & bj != 0u8) == (if pk & bj != 0u8 {
        cm != 0u8
    } else {
        c0 & bj != 0u8
    }) && ((x0 & !pk) & bj != 0u8) == (pk & bj == 0u8 && x0 & bj != 0u8)) by (bit_vector)
        requires
            bj == 1u8 || bj == 2u8 || bj == 4u8 || bj == 8u8 || bj == 16u8 || bj == 32u8,
            cm == 0u8 || cm == 0xFFu8,
    ;
    assert(pl.is_cell == new_is_cell(g));
    if pk & bj != 0u8 {
        assert(kpick(pl, j));
        if j < 2 {
            assert(pl.fresh_ref);
        }
    }
}

/// The records after the retag.
pub proof fn lemma_xnew_parts(ch: u8, d: XDrv, p: TPtr, g: Retag, s2: KState)
    requires
        d.hold.len() == 6,
    ensures
        ({
            let d2 = xnew(ch, d, p, g, s2);
            let pl = xpl(d, p, g, ch);
            &&& d2.s == s2
            &&& d2.tags == (if xadds(d, p, g) { d.tags.push(xc2(d, p, g, ch)) } else { d.tags })
            &&& d2.hold.len() == 6
            &&& forall|j: int| 0 <= j < 6 ==> #[trigger] d2.hold[j] == (if kpick(pl, j) {
                d.tags.len() as nat
            } else {
                d.hold[j]
            })
            &&& d2.roots == (if pl.grow {
                d.roots.update((d.s.tree_count + 1) as int, d.tags.len() as nat)
            } else {
                d.roots
            })
        }),
{
}

/// A retag from a known tag that creates a tag which is not a `Cell`, or a `Cell` a slot holds.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_xnb_fresh_known(a: AbsState, d: XDrv, q: nat, g: Retag, ch: u8)
    requires
        xrel(a, d),
        q < a.count,
        d.tags[q as int] <= 0xCDu8,
        !new_is_cell(g) || xpl(d, TPtr::Tag(q), g, ch).picked != 0u8,
    ensures
        ({
            let p = TPtr::Tag(q);
            let pl = xpl(d, p, g, ch);
            xfresh(a, d, tree_new_tag(a, p, g), xnew(ch, d, p, g, xs2(d, p, g, ch)), pl.below,
                pl.picked, pl.tree, pl.grow, xc2(d, p, g, ch))
        }),
{
    let p = TPtr::Tag(q);
    let pl = xpl(d, p, g, ch);
    let s2 = xs2(d, p, g, ch);
    let d2 = xnew(ch, d, p, g, s2);
    let b = tree_new_tag(a, p, g);
    let c2 = xc2(d, p, g, ch);
    let n = a.count;
    let c = d.tags[q as int];
    lemma_xstr_get(a, d);
    assert(xtag_ok(a, d, q));
    lemma_xnb_plan_known(d, p, g, ch);
    lemma_xnb_picks(d, p, g, ch);
    lemma_xnb_tag(d, p, g, ch);
    lemma_xnb_state(d, p, g, ch, 0);
    lemma_xnew_parts(ch, d, p, g, s2);
    lemma_add_node_ti_shape(a, Some(q), g);
    lemma_kbelow_lt(c);
    let x = eff(a, q);
    lemma_main_sets(a, q, q);
    lemma_ti_pair(a, q, x);
    assert(b == add_node(a, new_node(a, Some(q), n, g)));
    assert(b.nodes[n] == new_node(a, Some(q), n, g));
    assert(b.nodes[n].ancestors == a.nodes[q].ancestors.insert(n));
    assert(xfresh_base(a, d, b, d2, pl.below, pl.picked, pl.tree, pl.grow, c2)) by {
        assert forall|j: int| 0 <= j < 6 implies ((#[trigger] (pl.below & kbit(j)) != 0u8) == (
        kslot(d.s, j).chosen && b.nodes[n].ancestors.contains(d.hold[j]))) by {
            assert(xslot_ok(a, d, j));
            if kslot(d.s, j).chosen {
                lemma_main_sets(a, q, d.hold[j]);
            }
        }
        assert forall|j: int| #![trigger kslot(s2, j)] 0 <= j < 6 implies xfill_ok(kslot(d.s, j),
            kslot(s2, j), pl.picked & kbit(j) != 0u8, pl.below | pl.picked, pl.tree) by {
            lemma_xnb_fill(d, p, g, ch, j);
        }
        assert forall|i: int, j: int|
            0 <= i < 6 && 0 <= j < 6 && #[trigger] (pl.picked & kbit(i)) != 0u8 && #[trigger] (
            pl.picked & kbit(j)) != 0u8 implies i == j by {
            assert(kpick(pl, i) && kpick(pl, j));
        }
        assert forall|j: int| 0 <= j < 6 implies #[trigger] d2.hold[j] == (if pl.picked & kbit(j)
            != 0u8 {
            n
        } else {
            d.hold[j]
        }) by {}
        assert forall|j: int| 0 <= j < 6 implies #[trigger] xcell_ok(d, d2, b, n, pl.picked, j) by {
            lemma_xnb_cell_ok(d, p, g, ch, d2, b, n, j);
        }
        if pl.tree != 0 {
            assert(d.s.tree_count != 0);
            assert(a.nodes[q].ancestors.contains(d.roots[pl.tree as int]));
        } else {
            if d.s.tree_count == 0 && ktree_of(d.s, c) != 0 {
                assert(false);
            }
        }
        assert(pl.tree <= 13);
    }
}

/// A retag from a pointer created from an integer that creates a wildcard tree.
#[verifier::spinoff_prover]
pub proof fn lemma_xnb_fresh_int(a: AbsState, d: XDrv, g: Retag, ch: u8)
    requires
        xrel(a, d),
        xpl(d, TPtr::Int, g, ch).fresh,
    ensures
        ({
            let p = TPtr::Int;
            let pl = xpl(d, p, g, ch);
            xfresh(a, d, tree_new_tag(a, p, g), xnew(ch, d, p, g, xs2(d, p, g, ch)), pl.below,
                pl.picked, pl.tree, pl.grow, xc2(d, p, g, ch))
        }),
{
    let p = TPtr::Int;
    let pl = xpl(d, p, g, ch);
    let s2 = xs2(d, p, g, ch);
    let d2 = xnew(ch, d, p, g, s2);
    let b = tree_new_tag(a, p, g);
    let c2 = xc2(d, p, g, ch);
    let n = a.count;
    lemma_xstr_get(a, d);
    lemma_xnb_plan_int(d, g, ch);
    lemma_xnb_picks(d, p, g, ch);
    lemma_xnb_tag(d, p, g, ch);
    lemma_xnb_state(d, p, g, ch, 0);
    lemma_xnew_parts(ch, d, p, g, s2);
    lemma_add_node_ti_shape(a, None, g);
    assert(b == add_node(a, new_node(a, None, n, g)));
    assert(b.nodes[n] == new_node(a, None, n, g));
    assert(b.nodes[n].ancestors == ISet::<nat>::empty().insert(n));
    assert(xfresh_base(a, d, b, d2, pl.below, pl.picked, pl.tree, pl.grow, c2)) by {
        assert forall|j: int| 0 <= j < 6 implies ((#[trigger] (pl.below & kbit(j)) != 0u8) == (
        kslot(d.s, j).chosen && b.nodes[n].ancestors.contains(d.hold[j]))) by {
            assert(xslot_ok(a, d, j));
            lemma_kbit_nonzero(pl.below, j);
        }
        assert forall|j: int| #![trigger kslot(s2, j)] 0 <= j < 6 implies xfill_ok(kslot(d.s, j),
            kslot(s2, j), pl.picked & kbit(j) != 0u8, pl.below | pl.picked, pl.tree) by {
            lemma_xnb_fill(d, p, g, ch, j);
        }
        assert forall|i: int, j: int|
            0 <= i < 6 && 0 <= j < 6 && #[trigger] (pl.picked & kbit(i)) != 0u8 && #[trigger] (
            pl.picked & kbit(j)) != 0u8 implies i == j by {
            assert(kpick(pl, i) && kpick(pl, j));
        }
        assert forall|j: int| 0 <= j < 6 implies #[trigger] d2.hold[j] == (if pl.picked & kbit(j)
            != 0u8 {
            n
        } else {
            d.hold[j]
        }) by {}
        assert(((d.s.tree_count + 1) % 14) as int == d.s.tree_count + 1);
        assert(d2.roots[pl.tree as int] == n);
        assert forall|j: int| 0 <= j < 6 implies #[trigger] xcell_ok(d, d2, b, n, pl.picked, j) by {
            lemma_xnb_cell_ok(d, p, g, ch, d2, b, n, j);
        }
    }
}

/// A retag that fills no slot and creates no tree leaves the state as it is.
pub proof fn lemma_xnb_same(d: XDrv, p: TPtr, g: Retag, ch: u8)
    requires
        !xpl(d, p, g, ch).fresh || (xpl(d, p, g, ch).picked == 0u8 && !xpl(d, p, g, ch).grow),
    ensures
        xs2(d, p, g, ch) == (KState {
            lost: d.s.lost || (xpl(d, p, g, ch).tree_full && g.is_protected && !xpl(d, p, g,
                ch).is_cell),
            ..d.s
        }),
        !xpl(d, p, g, ch).grow,
        xpl(d, p, g, ch).picked == 0u8,
{
    let pl = xpl(d, p, g, ch);
    let s2 = xs2(d, p, g, ch);
    lemma_xnb_picks(d, p, g, ch);
    lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot(s2, j) == kslot(d.s, j) by {
        lemma_kbit_nonzero(0u8, j);
        assert(!kpick(pl, j));
        lemma_xnb_fill(d, p, g, ch, j);
    }
    lemma_xnb_state(d, p, g, ch, 0);
    assert(kslot(s2, 0) == kslot(d.s, 0) && kslot(s2, 1) == kslot(d.s, 1) && kslot(s2, 2)
        == kslot(d.s, 2) && kslot(s2, 3) == kslot(d.s, 3) && kslot(s2, 4) == kslot(d.s, 4)
        && kslot(s2, 5) == kslot(d.s, 5));
    lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
    let cm: u8 = if pl.is_cell { 0xFFu8 } else { 0u8 };
    let c0 = d.s.cell;
    let x0 = d.s.cexposed;
    assert((0u8 & cm) | (!0u8 & c0) == c0 && x0 & !0u8 == x0) by (bit_vector);
}

/// A retag for which the tree creates no tag.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_xnb_nonew(a: AbsState, d: XDrv, p: TPtr, g: Retag, ch: u8)
    requires
        xrel(a, d),
        !xadds(d, p, g),
    ensures
        tree_new_tag(a, p, g) == a,
        xnew(ch, d, p, g, xs2(d, p, g, ch)) == d,
{
    lemma_xstr_get(a, d);
    let pl = xpl(d, p, g, ch);
    match p {
        TPtr::Tag(q) => {},
        TPtr::Int => {
            lemma_xnb_plan_int(d, g, ch);
        },
        TPtr::Unknown => {},
    }
    assert(!pl.fresh);
    lemma_xnb_same(d, p, g, ch);
    lemma_xnew_parts(ch, d, p, g, xs2(d, p, g, ch));
    let d2 = xnew(ch, d, p, g, xs2(d, p, g, ch));
    lemma_xnb_picks(d, p, g, ch);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] d2.hold[j] == d.hold[j] by {
        lemma_kbit_nonzero(pl.picked, j);
    }
    assert(d2.hold =~= d.hold);
}

/// A retag whose new tag the code loses (the unknown tag): from a lost tag, from a pointer
/// created from an integer without `note_exposed` or with the wildcard trees full.
#[verifier::spinoff_prover]
pub proof fn lemma_xnb_lost(a: AbsState, d: XDrv, p: TPtr, g: Retag, ch: u8)
    requires
        xrel(a, d),
        xadds(d, p, g),
        !xpl(d, p, g, ch).fresh,
        xc2(d, p, g, ch) == WATCHED_UNKNOWN_TAG,
        p is Int || (p is Tag && d.tags[p->Tag_0 as int] == WATCHED_UNKNOWN_TAG),
        ti(tree_new_tag(a, p, g)),
        root_ok(tree_new_tag(a, p, g)),
    ensures
        xrel(tree_new_tag(a, p, g), xnew(ch, d, p, g, xs2(d, p, g, ch))),
{
    let pl = xpl(d, p, g, ch);
    let s2 = xs2(d, p, g, ch);
    let d2 = xnew(ch, d, p, g, s2);
    let b = tree_new_tag(a, p, g);
    let n = a.count;
    lemma_xstr_get(a, d);
    lemma_xnb_same(d, p, g, ch);
    lemma_xnew_parts(ch, d, p, g, s2);
    lemma_xnb_picks(d, p, g, ch);
    let parent: Option<nat> = match p {
        TPtr::Tag(q) => Some(q),
        _ => None,
    };
    lemma_add_node_ti_shape(a, parent, g);
    assert(b == add_node(a, new_node(a, parent, n, g)));
    assert(b.nodes[n] == new_node(a, parent, n, g));
    // No slot is above the new tag.
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(d.s, j).chosen implies !b.nodes[
        n].ancestors.contains(d.hold[j]) by {
        assert(xslot_ok(a, d, j));
        match p {
            TPtr::Tag(q) => {
                assert(xtag_ok(a, d, q));
                assert(kslot(d.s, j).chosen);
                assert(!a.nodes[q].ancestors.contains(d.hold[j]));
            },
            _ => {},
        }
    }
    assert(xfresh_base(a, d, b, d2, 0u8, 0u8, 0u8, false, WATCHED_UNKNOWN_TAG)) by {
        assert forall|j: int| 0 <= j < 6 implies ((#[trigger] (0u8 & kbit(j)) != 0u8) == (kslot(
            d.s, j).chosen && b.nodes[n].ancestors.contains(d.hold[j]))) by {
            lemma_kbit_nonzero(0u8, j);
        }
        assert forall|j: int| 0 <= j < 6 implies #[trigger] xcell_ok(d, d2, b, n, 0u8, j) by {
            lemma_kbit_nonzero(0u8, j);
        }
        assert forall|j: int| #![trigger kslot(s2, j)] 0 <= j < 6 implies xfill_ok(kslot(d.s, j),
            kslot(s2, j), 0u8 & kbit(j) != 0u8, 0u8 | 0u8, 0u8) by {
            lemma_kbit_nonzero(0u8, j);
        }
        assert forall|i: int, j: int|
            0 <= i < 6 && 0 <= j < 6 && #[trigger] (0u8 & kbit(i)) != 0u8 && #[trigger] (0u8
                & kbit(j)) != 0u8 implies i == j by {
            lemma_kbit_nonzero(0u8, i);
        }
        assert forall|j: int| 0 <= j < 6 implies #[trigger] d2.hold[j] == (if 0u8 & kbit(j) != 0u8 {
            n
        } else {
            d.hold[j]
        }) by {
            lemma_kbit_nonzero(0u8, j);
            lemma_kbit_nonzero(pl.picked, j);
        }
    }
    // The new tag's code tag: the unknown tag.
    assert(xtag_ok(b, d2, n)) by {
        assert(d2.tags[n as int] == WATCHED_UNKNOWN_TAG);
        match p {
            TPtr::Tag(q) => {
                assert(xtag_ok(a, d, q));
                lemma_main_sets(a, q, q);
                let x = eff(a, q);
                if b.nodes[n].cell {
                    assert(eff(b, n) == x);
                    assert(b.nodes[x] == a.nodes[x]);
                } else {
                    assert(eff(b, n) == n);
                }
            },
            _ => {
                assert(eff(b, n) == n);
            },
        }
    }
    lemma_xrel_newtag(a, d, b, d2, 0u8, 0u8, 0u8, false, WATCHED_UNKNOWN_TAG);
}

/// `watched_cell_tag`: a `Cell` reborrowed from a slot's own reference gets its mark, a `Cell`
/// of the root `WATCHED_ROOT_CELL_TAG`.
pub proof fn lemma_kcell_tag(s: KState, c: u8)
    requires
        c <= 0xCDu8,
    ensures
        kbelow(kcell_tag(c)) == kbelow(c),
        kcell_tag(c) <= 0xCDu8,
        kcell_tag(c) != 0u8,
        c == 0u8 ==> kcell_tag(c) == 0x80u8,
        0x40u8 <= c < 0x80u8 ==> 0x80u8 <= kcell_tag(c) < 0xC0u8,
        !(0x40u8 <= c < 0x80u8) && c != 0u8 ==> kcell_tag(c) == c,
        kcell_tag(c) & 63u8 == c & 63u8 || c >= 0xC0u8,
        ktree_of(s, kcell_tag(c)) == ktree_of(s, c),
        0x80u8 <= kcell_tag(c) < 0xC0u8 && kcell_tag(c) != 0x80u8 ==> 0x40u8 <= c < 0xC0u8 && c
            != 0x80u8 && c != 0x40u8,
{
    lemma_kbelow_lt(c);
    assert(0x40u8 <= c && c < 0x80u8 ==> ((c + 0x40u8) as u8) & 63u8 == c & 63u8) by (bit_vector);
    assert(0x80u8 & 63u8 == 0u8 && 0u8 & 63u8 == 0u8) by (bit_vector);
    assert(0x40u8 <= c && c < 0x80u8 && ((c + 0x40u8) as u8) != 0x80u8 ==> c != 0x40u8)
        by (bit_vector);
}

/// A retag that creates a `Cell` from a known tag, which no slot holds.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xnb_cell(a: AbsState, d: XDrv, q: nat, g: Retag, ch: u8)
    requires
        xrel(a, d),
        q < a.count,
        d.tags[q as int] <= 0xCDu8,
        new_is_cell(g),
        xpl(d, TPtr::Tag(q), g, ch).picked == 0u8,
        ti(tree_new_tag(a, TPtr::Tag(q), g)),
        root_ok(tree_new_tag(a, TPtr::Tag(q), g)),
    ensures
        xrel(tree_new_tag(a, TPtr::Tag(q), g), xnew(ch, d, TPtr::Tag(q), g, xs2(d, TPtr::Tag(q),
            g, ch))),
{
    let p = TPtr::Tag(q);
    let pl = xpl(d, p, g, ch);
    let s2 = xs2(d, p, g, ch);
    let d2 = xnew(ch, d, p, g, s2);
    let b = tree_new_tag(a, p, g);
    let n = a.count;
    let c = d.tags[q as int];
    let c2 = xc2(d, p, g, ch);
    lemma_xstr_get(a, d);
    assert(xtag_ok(a, d, q));
    lemma_xnb_plan_known(d, p, g, ch);
    lemma_xnb_tag(d, p, g, ch);
    assert(c2 == kcell_tag(c));
    lemma_xnb_same(d, p, g, ch);
    lemma_xnew_parts(ch, d, p, g, s2);
    lemma_xnb_picks(d, p, g, ch);
    lemma_add_node_ti_shape(a, Some(q), g);
    lemma_kbelow_lt(c);
    lemma_kcell_tag(d.s, c);
    let x = eff(a, q);
    lemma_main_sets(a, q, q);
    assert(b == add_node(a, new_node(a, Some(q), n, g)));
    assert(b.nodes[n] == new_node(a, Some(q), n, g));
    assert(b.nodes[n].cell && b.nodes[n].alias == x);
    let bc = kbelow(c);
    assert(xfresh_base(a, d, b, d2, bc, 0u8, 0u8, false, c2)) by {
        assert forall|j: int| 0 <= j < 6 implies ((#[trigger] (bc & kbit(j)) != 0u8) == (kslot(d.s,
            j).chosen && b.nodes[n].ancestors.contains(d.hold[j]))) by {
            assert(xslot_ok(a, d, j));
            if kslot(d.s, j).chosen {
                lemma_main_sets(a, q, d.hold[j]);
            }
        }
        assert forall|j: int| #![trigger kslot(s2, j)] 0 <= j < 6 implies xfill_ok(kslot(d.s, j),
            kslot(s2, j), 0u8 & kbit(j) != 0u8, bc | 0u8, 0u8) by {
            lemma_kbit_nonzero(0u8, j);
        }
        assert forall|i: int, j: int|
            0 <= i < 6 && 0 <= j < 6 && #[trigger] (0u8 & kbit(i)) != 0u8 && #[trigger] (0u8
                & kbit(j)) != 0u8 implies i == j by {
            lemma_kbit_nonzero(0u8, i);
        }
        assert forall|j: int| 0 <= j < 6 implies #[trigger] d2.hold[j] == (if 0u8 & kbit(j) != 0u8 {
            n
        } else {
            d.hold[j]
        }) by {
            lemma_kbit_nonzero(0u8, j);
            lemma_kbit_nonzero(pl.picked, j);
        }
        assert forall|j: int| 0 <= j < 6 implies #[trigger] xcell_ok(d, d2, b, n, 0u8, j) by {
            lemma_kbit_nonzero(0u8, j);
        }
    }
    assert(xtag_ok(b, d2, n)) by {
        assert(d2.tags[n as int] == c2);
        assert(eff(b, n) == x);
        assert(b.nodes[x] == a.nodes[x]);
        assert(ktree_of(d.s, c2) == ktree_of(d.s, c));
        assert forall|j: int| 0 <= j < 6 implies ((#[trigger] (kbelow(c2) & kbit(j)) != 0u8) == (
        kslot(d2.s, j).chosen && b.nodes[n].ancestors.contains(d2.hold[j]))) by {
            assert(kbelow(c2) == bc);
        }
        if (c2 < 0x40u8 && c2 != 0) || c2 >= 0xC0u8 {
            assert(c2 == c);
            assert(!xany(d2, n)) by {
                assert forall|j: int| 0 <= j < 6 implies !#[trigger] xheld(d2, j, n) by {
                    assert(xslot_ok(a, d, j));
                }
            }
        }
    }
    lemma_xrel_newtag(a, d, b, d2, bc, 0u8, 0u8, false, c2);
}

/// The new tag of a retag (after its read) keeps the relation.
pub proof fn lemma_xrel_new_tag(a: AbsState, d: XDrv, p: TPtr, g: Retag, ch: u8)
    requires
        xrel(a, d),
        ti(tree_new_tag(a, p, g)),
        root_ok(tree_new_tag(a, p, g)),
    ensures
        xrel(tree_new_tag(a, p, g), xnew(ch, d, p, g, xs2(d, p, g, ch))),
{
    lemma_xstr_get(a, d);
    let pl = xpl(d, p, g, ch);
    if !xadds(d, p, g) {
        lemma_xnb_nonew(a, d, p, g, ch);
    } else {
        match p {
            TPtr::Tag(q) => {
                assert(xtag_ok(a, d, q));
                let c = d.tags[q as int];
                if c == WATCHED_UNKNOWN_TAG {
                    lemma_xnb_tag(d, p, g, ch);
                    lemma_xnb_lost(a, d, p, g, ch);
                } else if new_is_cell(g) && pl.picked == 0u8 {
                    lemma_xnb_cell(a, d, q, g, ch);
                } else {
                    lemma_xnb_fresh_known(a, d, q, g, ch);
                    lemma_xfresh_tag_new(a, d, tree_new_tag(a, p, g), xnew(ch, d, p, g, xs2(d, p,
                        g, ch)), pl.below, pl.picked, pl.tree, pl.grow, xc2(d, p, g, ch));
                    lemma_xrel_newtag(a, d, tree_new_tag(a, p, g), xnew(ch, d, p, g, xs2(d, p, g,
                        ch)), pl.below, pl.picked, pl.tree, pl.grow, xc2(d, p, g, ch));
                }
            },
            TPtr::Int => {
                lemma_xnb_plan_int(d, g, ch);
                if pl.fresh {
                    lemma_xnb_fresh_int(a, d, g, ch);
                    lemma_xfresh_tag_new(a, d, tree_new_tag(a, p, g), xnew(ch, d, p, g, xs2(d, p,
                        g, ch)), pl.below, pl.picked, pl.tree, pl.grow, xc2(d, p, g, ch));
                    lemma_xrel_newtag(a, d, tree_new_tag(a, p, g), xnew(ch, d, p, g, xs2(d, p, g,
                        ch)), pl.below, pl.picked, pl.tree, pl.grow, xc2(d, p, g, ch));
                } else {
                    lemma_xnb_tag(d, p, g, ch);
                    lemma_xnb_lost(a, d, p, g, ch);
                }
            },
            TPtr::Unknown => {},
        }
    }
}

// =============================================================================================
// Runs
// =============================================================================================

/// An event the tree accepts keeps the relation.
pub proof fn lemma_xrel_step(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, ev: TEv, code: u8,
    d2: XDrv)
    requires
        xrel(a, d),
        xstep(ch, d, ev, code, d2),
        tree_step(a, ev) is Ok,
    ensures
        xrel(tree_step(a, ev)->Ok_0, d2),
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
    lemma_step_ti(a, ev);
    lemma_root_step(a, ev);
    match ev {
        TEv::Access(p, wr) => {
            lemma_access_tshape(a, p, wr);
            lemma_kaccess_kshape(d.s, xtag(d, p), wr, true);
            lemma_xrel_shape(a, d, b, kaccess(d.s, xtag(d, p), wr, true).1);
        },
        TEv::Dealloc(p) => {
            assert(tree_access(a, p, true) is Ok);
            assert(b == tree_access(a, p, true)->Ok_0);
            lemma_access_tshape(a, p, true);
            lemma_kdealloc_kshape(d.s, xtag(d, p), true);
            lemma_xrel_shape(a, d, b, kdealloc(d.s, xtag(d, p), true).1);
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_end_tshape(a, t);
                lemma_kend_kshape(d.s, d.tags[t as int]);
                lemma_xrel_shape(a, d, b, kend(d.s, d.tags[t as int]).1);
            } else {
                assert(b == a);
            }
        },
        TEv::Expose(p) => {
            lemma_xrel_expose(a, d, p);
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
            assert(d2 == xnew(ch(n), d1, p, g, xs2(d1, p, g, ch(n))));
            lemma_xrel_new_tag(a1, d1, p, g, ch(n));
        },
    }
}

/// The start.
pub proof fn lemma_xrel_init(d: XDrv)
    requires
        xinit(d),
    ensures
        xrel(tree_init(), d),
{
    let a = tree_init();
    lemma_ti_init();
    assert(root_ok(a)) by {
        assert forall|t: nat| t < a.count && a.nodes[t].main implies #[trigger] a.nodes[
            t].ancestors.contains(0nat) by {}
    }
    assert(0u8 & 63u8 == 0u8) by (bit_vector);
    assert(kbelow(0u8) == 0u8);
    assert forall|j: int| 0 <= j < 6 implies (0u8 & #[trigger] kbit(j)) == 0u8 by {
        lemma_kbit_nonzero(0u8, j);
    }
    assert(xstr(a, d)) by {
        reveal(xstr);
        assert forall|j: int| 0 <= j < 6 implies #[trigger] xslot_ok(a, d, j) by {
            assert((0u8 & kbit(j)) == 0u8);
        }
        assert forall|e: nat| e < a.count implies #[trigger] xtag_ok(a, d, e) by {
            assert(e == 0);
            assert(d.tags[0] == 0u8);
            assert forall|j: int| 0 <= j < 6 implies ((#[trigger] (kbelow(0u8) & kbit(j))) != 0u8)
                == (kslot(d.s, j).chosen && a.nodes[0nat].ancestors.contains(d.hold[j])) by {
                lemma_kbit_nonzero(0u8, j);
            }
        }
    }
    assert(xexr(a, d)) by {
        reveal(xexr);
        assert(xexp(a, d)) by {
            assert forall|j: int|
                0 <= j < 6 && #[trigger] (d.s.cexposed & kbit(j)) != 0u8 implies kslot(d.s,
                j).chosen && exists|x: nat| xcrep(a, d, x, j) by {
                assert((0u8 & kbit(j)) == 0u8);
            }
        }
    }
}

/// Theorem 14 (Part E, phase 1: the structure). Take any run of the code (any choices of the
/// slots), on events with pointers created from integers, and any prefix of it the tree
/// accepts. Then the code's slots, tags, trees and exposures are the tree's (`xrel`): each
/// filled slot holds a tag of the tree, its `anc` bits are its ancestors among the slots, its
/// `tree` is its tag's tree, `tree_older` records which slots are older than each wildcard
/// tree's root, the exposed tags are the exposed slots and the root (or `many_exposed` or
/// `unknown_exposed` is set), and every tag of the tree has its code tag.
pub proof fn theorem_kstruct(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    k: nat)
    requires
        xtrace(ch, evs, tr, codes),
        k <= evs.len(),
        tree_ok(evs.take(k as int)),
    ensures
        xrel(tree_run(evs.take(k as int))->Ok_0, tr[k as int]),
    decreases k,
{
    if k == 0 {
        assert(evs.take(0) =~= Seq::<TEv>::empty());
        lemma_xrel_init(tr[0]);
    } else {
        let cur = evs.take(k as int);
        let pre = evs.take(k - 1);
        assert(cur.drop_last() =~= pre);
        assert(cur.last() == evs[k - 1]);
        lemma_tree_prefix(cur);
        theorem_kstruct(ch, evs, tr, codes, (k - 1) as nat);
        let j = (k - 1) as int;
        assert(xstep(ch, tr[j], evs[j], codes[j], tr[j + 1]));
        assert(j + 1 == k as int);
        lemma_xrel_step(ch, tree_run(pre)->Ok_0, tr[j], evs[j], codes[j], tr[k as int]);
    }
}

// =============================================================================================
// The wildcard decision (theorem 15)
// =============================================================================================

// ---------------------------------------------------------------------------------------------
// The masks of `watched_wildcard`, slot by slot
// ---------------------------------------------------------------------------------------------

/// A candidate slot is filled.
pub proof fn lemma_kcand_chosen(x: WatchedSlot, cell: bool, cexp: bool, wr: bool)
    ensures
        kcand(x, cell, cexp, wr) ==> x.chosen,
{
}

#[verifier::spinoff_prover]
pub proof fn lemma_kcands_j(s: KState, wr: bool, j: int)
    requires
        0 <= j < 6,
    ensures
        (kcands(s, wr) & kbit(j) != 0u8) == kcand(kslot(s, j), s.cell & kbit(j) != 0u8, s.cexposed
            & kbit(j) != 0u8, wr),
        kcands(s, wr) & kbit(j) != 0u8 ==> kslot(s, j).chosen,
        kcands(s, wr) < 64,
{
    hide(kcand);
    hide(m6);
    hide(kcands);
    let c = s.cell;
    let x = s.cexposed;
    let k0 = kcand(s.w, c & 1 != 0, x & 1 != 0, wr);
    let k1 = kcand(s.t, c & 2 != 0, x & 2 != 0, wr);
    let k2 = kcand(s.e1, c & 4 != 0, x & 4 != 0, wr);
    let k3 = kcand(s.e2, c & 8 != 0, x & 8 != 0, wr);
    let k4 = kcand(s.e3, c & 16 != 0, x & 16 != 0, wr);
    let k5 = kcand(s.e4, c & 32 != 0, x & 32 != 0, wr);
    assert(kcands(s, wr) == m6(k0, k1, k2, k3, k4, k5)) by {
        reveal(kcands);
    }
    lemma_m6_bit6(k0, k1, k2, k3, k4, k5);
    let y = kslot(s, j);
    lemma_kcand_chosen(y, c & kbit(j) != 0u8, x & kbit(j) != 0u8, wr);
    if j == 0 {
        assert(y == s.w && kbit(j) == 1u8);
    } else if j == 1 {
        assert(y == s.t && kbit(j) == 2u8);
    } else if j == 2 {
        assert(y == s.e1 && kbit(j) == 4u8);
    } else if j == 3 {
        assert(y == s.e2 && kbit(j) == 8u8);
    } else if j == 4 {
        assert(y == s.e3 && kbit(j) == 16u8);
    } else {
        assert(y == s.e4 && kbit(j) == 32u8);
    }
}

pub proof fn lemma_ktree_slots_j(s: KState, t: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        (ktree_slots(s, t) & kbit(j) != 0u8) == (kslot(s, j).chosen && kslot(s, j).tree == t),
        ktree_slots(s, t) < 64,
{
    lemma_m6_kbit(s.w.chosen && s.w.tree == t, s.t.chosen && s.t.tree == t, s.e1.chosen
        && s.e1.tree == t, s.e2.chosen && s.e2.tree == t, s.e3.chosen && s.e3.tree == t,
        s.e4.chosen && s.e4.tree == t, j);
    lemma_m6_bit6(s.w.chosen && s.w.tree == t, s.t.chosen && s.t.tree == t, s.e1.chosen
        && s.e1.tree == t, s.e2.chosen && s.e2.tree == t, s.e3.chosen && s.e3.tree == t,
        s.e4.chosen && s.e4.tree == t);
}

/// One bit of an AND, an OR, of six masks.
pub proof fn lemma_and6_bit(m0: u8, m1: u8, m2: u8, m3: u8, m4: u8, m5: u8, b: u8)
    requires
        b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
    ensures
        ((m0 & m1 & m2 & m3 & m4 & m5) & b != 0u8) == (m0 & b != 0u8 && m1 & b != 0u8 && m2 & b
            != 0u8 && m3 & b != 0u8 && m4 & b != 0u8 && m5 & b != 0u8),
        ((m0 | m1 | m2 | m3 | m4 | m5) & b != 0u8) == (m0 & b != 0u8 || m1 & b != 0u8 || m2 & b
            != 0u8 || m3 & b != 0u8 || m4 & b != 0u8 || m5 & b != 0u8),
        63u8 & b != 0u8,
        0u8 & b == 0u8,
{
    assert(((m0 & m1 & m2 & m3 & m4 & m5) & b != 0u8) == (m0 & b != 0u8 && m1 & b != 0u8 && m2 & b
        != 0u8 && m3 & b != 0u8 && m4 & b != 0u8 && m5 & b != 0u8) && ((m0 | m1 | m2 | m3 | m4
        | m5) & b != 0u8) == (m0 & b != 0u8 || m1 & b != 0u8 || m2 & b != 0u8 || m3 & b != 0u8
        || m4 & b != 0u8 || m5 & b != 0u8) && 63u8 & b != 0u8 && 0u8 & b == 0u8) by (bit_vector)
        requires
            b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
    ;
}

/// Slot `i` is an ancestor of every slot of `c` (`watched_paths_all`).
pub proof fn lemma_kpaths_all_j(s: KState, c: u8, i: int)
    requires
        0 <= i < 6,
    ensures
        (kpaths_all(s, c) & kbit(i) != 0u8) == (forall|j: int|
            0 <= j < 6 && #[trigger] (c & kbit(j)) != 0u8 ==> kslot(s, j).anc & kbit(i) != 0u8),
{
    let b = kbit(i);
    let t0 = if c & 1 != 0 { s.w.anc } else { 63u8 };
    let t1 = if c & 2 != 0 { s.t.anc } else { 63u8 };
    let t2 = if c & 4 != 0 { s.e1.anc } else { 63u8 };
    let t3 = if c & 8 != 0 { s.e2.anc } else { 63u8 };
    let t4 = if c & 16 != 0 { s.e3.anc } else { 63u8 };
    let t5 = if c & 32 != 0 { s.e4.anc } else { 63u8 };
    assert(kpaths_all(s, c) == t0 & t1 & t2 & t3 & t4 & t5);
    lemma_and6_bit(t0, t1, t2, t3, t4, t5, b);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
    if forall|j: int| 0 <= j < 6 && #[trigger] (c & kbit(j)) != 0u8 ==> kslot(s, j).anc & kbit(i)
        != 0u8 {
        assert((c & kbit(0)) != 0u8 ==> kslot(s, 0).anc & b != 0u8);
        assert((c & kbit(1)) != 0u8 ==> kslot(s, 1).anc & b != 0u8);
        assert((c & kbit(2)) != 0u8 ==> kslot(s, 2).anc & b != 0u8);
        assert((c & kbit(3)) != 0u8 ==> kslot(s, 3).anc & b != 0u8);
        assert((c & kbit(4)) != 0u8 ==> kslot(s, 4).anc & b != 0u8);
        assert((c & kbit(5)) != 0u8 ==> kslot(s, 5).anc & b != 0u8);
    }
}

/// Slot `i` is an ancestor of some slot of `c` (`watched_paths_any`).
pub proof fn lemma_kpaths_any_j(s: KState, c: u8, i: int)
    requires
        0 <= i < 6,
    ensures
        (kpaths_any(s, c) & kbit(i) != 0u8) == (exists|j: int|
            0 <= j < 6 && #[trigger] (c & kbit(j)) != 0u8 && kslot(s, j).anc & kbit(i) != 0u8),
{
    let b = kbit(i);
    let t0 = if c & 1 != 0 { s.w.anc } else { 0u8 };
    let t1 = if c & 2 != 0 { s.t.anc } else { 0u8 };
    let t2 = if c & 4 != 0 { s.e1.anc } else { 0u8 };
    let t3 = if c & 8 != 0 { s.e2.anc } else { 0u8 };
    let t4 = if c & 16 != 0 { s.e3.anc } else { 0u8 };
    let t5 = if c & 32 != 0 { s.e4.anc } else { 0u8 };
    assert(kpaths_any(s, c) == t0 | t1 | t2 | t3 | t4 | t5);
    lemma_and6_bit(t0, t1, t2, t3, t4, t5, b);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
    if kpaths_any(s, c) & b != 0u8 {
        if t0 & b != 0u8 {
            assert((c & kbit(0)) != 0u8 && kslot(s, 0).anc & b != 0u8);
        } else if t1 & b != 0u8 {
            assert((c & kbit(1)) != 0u8 && kslot(s, 1).anc & b != 0u8);
        } else if t2 & b != 0u8 {
            assert((c & kbit(2)) != 0u8 && kslot(s, 2).anc & b != 0u8);
        } else if t3 & b != 0u8 {
            assert((c & kbit(3)) != 0u8 && kslot(s, 3).anc & b != 0u8);
        } else if t4 & b != 0u8 {
            assert((c & kbit(4)) != 0u8 && kslot(s, 4).anc & b != 0u8);
        } else {
            assert((c & kbit(5)) != 0u8 && kslot(s, 5).anc & b != 0u8);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The tree's and the code's parameters of a wildcard access
// ---------------------------------------------------------------------------------------------

/// The code's `own` and `older` for an access from wildcard tree `t` (0: through a pointer
/// created from an integer).
pub open spec fn xown(d: XDrv, t: u8) -> u8 {
    if t == 0 {
        0u8
    } else {
        ktree_slots(d.s, t)
    }
}

pub open spec fn xolder(d: XDrv, t: u8) -> u8 {
    if t == 0 {
        0u8
    } else {
        d.s.tree_older[t as int]
    }
}

/// The tree's: the source tree's tags and its root.
pub open spec fn xown_set(a: AbsState, d: XDrv, t: u8) -> ISet<nat> {
    if t == 0 {
        ISet::empty()
    } else {
        tree_set(a, d.roots[t as int])
    }
}

pub open spec fn xroot(d: XDrv, t: u8) -> Option<nat> {
    if t == 0 {
        None
    } else {
        Some(d.roots[t as int])
    }
}

/// The tags the slots hold.
pub open spec fn xset(d: XDrv) -> ISet<nat> {
    ISet::new(|x: nat| xany(d, x))
}

/// The code's mask of the slots of the allocation's tree.
pub open spec fn xmain(s: KState) -> u8 {
    if s.tree_count == 0 {
        kchosen(s)
    } else {
        ktree_slots(s, 0)
    }
}

/// The exposed slots outside the source tree that hold no `Cell` have the tree's candidacy (a
/// `Cell` slot is a candidate exactly when it is exposed).
pub open spec fn xcand_ok(a: AbsState, d: XDrv, own: u8, wr: bool) -> bool {
    forall|j: int|
        0 <= j < 6 && #[trigger] kslot(d.s, j).chosen && kslot(d.s, j).exposed && own & kbit(j)
            == 0u8 && d.s.cell & kbit(j) == 0u8 ==> cand_fn(kslot(d.s, j), wr) == is_cand(a,
            d.hold[j], wr)
}

/// The premises of the decision: the code decides (no flag is set) and the candidacy of the
/// exposed slots is the tree's.
pub open spec fn xdec_pre(a: AbsState, d: XDrv, t: u8, wr: bool) -> bool {
    &&& xrel(a, d)
    &&& t <= d.s.tree_count
    &&& !d.s.many_exposed
    &&& !d.s.unknown_exposed
    &&& kmaybe_disabled(d.s) & kexposed(d.s) & !xown(d, t) == 0u8
    &&& xcand_ok(a, d, xown(d, t), wr)
}

/// The watched tags the decision reads: the slots' tags, and the exposed `Cell`s recorded in a
/// slot's `cexposed` or as the root.
pub open spec fn xset2(a: AbsState, d: XDrv) -> ISet<nat> {
    ISet::new(|x: nat| xany(d, x) || (d.s.root_exposed && xcroot(a, d, x)) || xcexp(a, d, x))
}

/// The code's candidacy of slot `j`, as the tree sees it: its tag, or a `Cell` recorded in its
/// `cexposed`, which allows any access.
pub open spec fn xscand(a: AbsState, d: XDrv, own: ISet<nat>, wr: bool, j: int) -> bool {
    wcand(a, own, d.hold[j], wr) || ((d.s.cexposed & kbit(j)) != 0u8 && !own.contains(d.hold[j]))
}

/// A watched tag that stands for slot `j` in the decision: its tag, or a `Cell` recorded in its
/// `cexposed`.
pub open spec fn xstands(a: AbsState, d: XDrv, c: nat, j: int) -> bool {
    c == d.hold[j] || ((d.s.cexposed & kbit(j)) != 0u8 && xcrep(a, d, c, j))
}

/// A tag that stands for a slot has the slot's ancestors among the slots, its tree, its source
/// tree membership and its age against the wildcard trees' roots.
pub proof fn lemma_xstands(a: AbsState, d: XDrv, t: u8, c: nat, j: int)
    requires
        xrel(a, d),
        t <= d.s.tree_count,
        0 <= j < 6,
        kslot(d.s, j).chosen,
        xstands(a, d, c, j),
    ensures
        c < a.count,
        forall|i: int|
            0 <= i < 6 && #[trigger] kslot(d.s, i).chosen ==> (kslot(d.s, j).anc & kbit(i)
                != 0u8) == a.nodes[c].ancestors.contains(d.hold[i]),
        a.nodes[c].main == a.nodes[d.hold[j]].main,
        xown_set(a, d, t).contains(c) == xown_set(a, d, t).contains(d.hold[j]),
        t != 0 ==> (c < d.roots[t as int]) == (d.hold[j] < d.roots[t as int]),
        c != d.hold[j] ==> a.nodes[c].cell && a.nodes[c].exposed,
        xset2(a, d).contains(c),
{
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    let h = d.hold[j];
    assert(xslot_ok(a, d, j));
    if c == h {
        assert forall|i: int| 0 <= i < 6 && #[trigger] kslot(d.s, i).chosen implies (kslot(d.s,
            j).anc & kbit(i) != 0u8) == a.nodes[c].ancestors.contains(d.hold[i]) by {
            assert(xanc_ok(a, d, j, i));
        }
        assert(xheld(d, j, c));
    } else {
        assert(xcrep(a, d, c, j));
        lemma_ti_pair(a, c, h);
        assert forall|i: int| 0 <= i < 6 && #[trigger] kslot(d.s, i).chosen implies (kslot(d.s,
            j).anc & kbit(i) != 0u8) == a.nodes[c].ancestors.contains(d.hold[i]) by {
            assert(xanc_ok(a, d, j, i));
        }
        if t != 0 {
            let r = d.roots[t as int];
            assert(xroot_ok(a, d, t as int));
            if a.nodes[c].ancestors.contains(r) && !a.nodes[h].ancestors.contains(r) {
                reveal(ti);
                if r <= h {
                    assert(a.nodes[h].ancestors.contains(r));
                } else {
                    assert(a.nodes[r].ancestors.contains(h));
                }
            }
        }
        assert(xcexp(a, d, c));
    }
}

/// A slot's holder, as a member of `xset`./// A slot's holder, as a member of `xset`.
pub proof fn lemma_xset_has(d: XDrv, j: int)
    requires
        0 <= j < 6,
        kslot(d.s, j).chosen,
    ensures
        xset(d).contains(d.hold[j]),
{
    assert(xheld(d, j, d.hold[j]));
    assert(xany(d, d.hold[j]));
}

/// A member of `xset` is a slot's holder.
pub proof fn lemma_xset_get(d: XDrv, x: nat) -> (j: int)
    requires
        xset(d).contains(x),
    ensures
        0 <= j < 6,
        kslot(d.s, j).chosen,
        d.hold[j] == x,
{
    if xheld(d, 0, x) {
        0
    } else if xheld(d, 1, x) {
        1
    } else if xheld(d, 2, x) {
        2
    } else if xheld(d, 3, x) {
        3
    } else if xheld(d, 4, x) {
        4
    } else {
        5
    }
}

/// The source tree, slot by slot; its tags are not in the allocation's tree.
pub proof fn lemma_xdec_own(a: AbsState, d: XDrv, t: u8, j: int)
    requires
        xrel(a, d),
        t <= d.s.tree_count,
        0 <= j < 6,
        kslot(d.s, j).chosen,
    ensures
        (xown(d, t) & kbit(j) != 0u8) == xown_set(a, d, t).contains(d.hold[j]),
        xown(d, t) < 64,
        forall|v: nat| #[trigger] xown_set(a, d, t).contains(v) ==> !a.nodes[v].main,
        t != 0 ==> !xown_set(a, d, t).contains(0nat),
{
    lemma_xstr_get(a, d);
    assert(xslot_ok(a, d, j));
    let h = d.hold[j];
    if t == 0 {
        lemma_kbit_nonzero(0u8, j);
    } else {
        let r = d.roots[t as int];
        assert(xroot_ok(a, d, t as int));
        lemma_ktree_slots_j(d.s, t, j);
        reveal(ti);
        if xown_set(a, d, t).contains(h) {
            assert(a.nodes[h].ancestors.contains(r));
            assert(!a.nodes[h].main);
            let tj = kslot(d.s, j).tree;
            assert(tj != 0);
            let r2 = d.roots[tj as int];
            assert(a.nodes[h].ancestors.contains(r2));
            assert(xroot_ok(a, d, tj as int));
            if r <= r2 {
                assert(a.nodes[r2].ancestors.contains(r));
            } else {
                assert(a.nodes[r].ancestors.contains(r2));
            }
            assert(r == r2);
            assert(xroots_inj(d, t as int, tj as int));
        }
        assert forall|v: nat| #[trigger] xown_set(a, d, t).contains(v) implies !a.nodes[v].main by {
            assert(a.nodes[v].ancestors.contains(r));
        }
        assert(root_ok(a));
    }
}

/// The source tree's tags are not in the allocation's tree, nor the root.
pub proof fn lemma_xown_nonmain(a: AbsState, d: XDrv, t: u8)
    requires
        xrel(a, d),
        t <= d.s.tree_count,
    ensures
        forall|v: nat| #[trigger] xown_set(a, d, t).contains(v) ==> !a.nodes[v].main,
        t != 0 ==> !xown_set(a, d, t).contains(0nat),
{
    lemma_xstr_get(a, d);
    if t != 0 {
        let r = d.roots[t as int];
        assert(xroot_ok(a, d, t as int));
        reveal(ti);
        assert forall|v: nat| #[trigger] xown_set(a, d, t).contains(v) implies !a.nodes[v].main by {
            assert(a.nodes[v].ancestors.contains(r));
        }
        assert(root_ok(a));
    }
}

/// The allocation's tree, slot by slot.
pub proof fn lemma_xdec_main(a: AbsState, d: XDrv, j: int)
    requires
        xrel(a, d),
        0 <= j < 6,
        kslot(d.s, j).chosen,
    ensures
        (xmain(d.s) & kbit(j) != 0u8) == a.nodes[d.hold[j]].main,
        xmain(d.s) < 64,
{
    lemma_xstr_get(a, d);
    assert(xslot_ok(a, d, j));
    lemma_kmasks_j(d.s, j);
    lemma_ktree_slots_j(d.s, 0, j);
    lemma_m6_bit6(d.s.w.chosen, d.s.t.chosen, d.s.e1.chosen, d.s.e2.chosen, d.s.e3.chosen,
        d.s.e4.chosen);
}

/// The candidates outside the source tree, slot by slot.
pub proof fn lemma_xdec_cand(a: AbsState, d: XDrv, t: u8, wr: bool, j: int)
    requires
        xdec_pre(a, d, t, wr),
        0 <= j < 6,
        kslot(d.s, j).chosen,
    ensures
        ((kcands(d.s, wr) & !xown(d, t)) & kbit(j) != 0u8) == xscand(a, d, xown_set(a, d, t), wr,
            j),
{
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    assert(xslot_ok(a, d, j));
    assert(xslot_exp(a, d, j));
    lemma_kcands_j(d.s, wr, j);
    lemma_xdec_own(a, d, t, j);
    lemma_andnot_bits6(kcands(d.s, wr), xown(d, t), j);
}

/// A mask's bit `j` through `& !x`, for a slot `j`.
pub proof fn lemma_andnot_bits6(m: u8, x: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        ((m & !x) & kbit(j) != 0u8) == (m & kbit(j) != 0u8 && x & kbit(j) == 0u8),
        ((m & x) & kbit(j) != 0u8) == (m & kbit(j) != 0u8 && x & kbit(j) != 0u8),
{
    let b = kbit(j);
    assert(((m & !x) & b != 0u8) == (m & b != 0u8 && x & b == 0u8) && ((m & x) & b != 0u8) == (m
        & b != 0u8 && x & b != 0u8)) by (bit_vector)
        requires
            b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
    ;
}

/// `watched_wildcard`'s candidates outside the source tree, and those of the allocation's tree.
pub open spec fn xcands(d: XDrv, t: u8, wr: bool) -> u8 {
    kcands(d.s, wr) & !xown(d, t)
}

pub open spec fn xmcands(d: XDrv, t: u8, wr: bool) -> u8 {
    xcands(d, t, wr) & xmain(d.s)
}

/// A main candidate of the code, slot by slot.
pub proof fn lemma_xdec_mcand(a: AbsState, d: XDrv, t: u8, wr: bool, j: int)
    requires
        xdec_pre(a, d, t, wr),
        0 <= j < 6,
        kslot(d.s, j).chosen,
    ensures
        (xmcands(d, t, wr) & kbit(j) != 0u8) == (xscand(a, d, xown_set(a, d, t), wr, j)
            && a.nodes[d.hold[j]].main),
        (xcands(d, t, wr) & kbit(j) != 0u8) == xscand(a, d, xown_set(a, d, t), wr, j),
{
    lemma_xdec_cand(a, d, t, wr, j);
    lemma_xdec_main(a, d, j);
    lemma_andnot_bits6(xcands(d, t, wr), xmain(d.s), j);
}

/// A candidate slot has a watched tag that stands for it and is a candidate.
pub proof fn lemma_xscand_get(a: AbsState, d: XDrv, t: u8, wr: bool, j: int) -> (c: nat)
    requires
        xdec_pre(a, d, t, wr),
        0 <= j < 6,
        kslot(d.s, j).chosen,
        xscand(a, d, xown_set(a, d, t), wr, j),
    ensures
        xstands(a, d, c, j),
        sw_cand(a, xset2(a, d), xown_set(a, d, t), wr, c),
        a.nodes[d.hold[j]].main ==> sw_mcand(a, xset2(a, d), xown_set(a, d, t), wr, c),
{
    lemma_xexr_get(a, d);
    let own = xown_set(a, d, t);
    let h = d.hold[j];
    if wcand(a, own, h, wr) {
        lemma_xstands(a, d, t, h, j);
        h
    } else {
        assert((d.s.cexposed & kbit(j)) != 0u8);
        let x = choose|x: nat| xcrep(a, d, x, j);
        assert(xstands(a, d, x, j));
        lemma_xstands(a, d, t, x, j);
        assert(is_cand(a, x, wr));
        x
    }
}

/// A candidate among the watched tags stands for a candidate slot, or is a `Cell` recorded as
/// the root (`6`).
pub proof fn lemma_xset2_get(a: AbsState, d: XDrv, t: u8, wr: bool, c: nat) -> (j: int)
    requires
        xdec_pre(a, d, t, wr),
        sw_cand(a, xset2(a, d), xown_set(a, d, t), wr, c),
    ensures
        0 <= j <= 6,
        j < 6 ==> kslot(d.s, j).chosen && xstands(a, d, c, j) && xscand(a, d, xown_set(a, d, t),
            wr, j),
        j == 6 ==> d.s.root_exposed && xcroot(a, d, c),
{
    let own = xown_set(a, d, t);
    if xany(d, c) {
        let j = lemma_xset_get(d, c);
        lemma_xstands(a, d, t, c, j);
        j
    } else if xcexp(a, d, c) {
        let j = choose|j: int|
            0 <= j < 6 && kslot(d.s, j).chosen && (d.s.cexposed & kbit(j)) != 0u8 && #[trigger] xcrep(
                a, d, c, j);
        assert(xstands(a, d, c, j));
        lemma_xstands(a, d, t, c, j);
        j
    } else {
        6
    }
}

/// A `Cell` recorded as the root is a main candidate below no slot, older than every wildcard
/// tree.
pub proof fn lemma_xcroot_cand(a: AbsState, d: XDrv, t: u8, wr: bool, x: nat)
    requires
        xdec_pre(a, d, t, wr),
        d.s.root_exposed,
        xcroot(a, d, x),
    ensures
        sw_mcand(a, xset2(a, d), xown_set(a, d, t), wr, x),
        forall|i: int| 0 <= i < 6 && #[trigger] kslot(d.s, i).chosen ==> !a.nodes[x].ancestors.contains(d.hold[i]),
        t != 0 ==> x < d.roots[t as int],
{
    lemma_xown_nonmain(a, d, t);
    assert(xset2(a, d).contains(x));
    assert(is_cand(a, x, wr));
}

/// The root, or a `Cell` recorded as it, when `root_exposed` is set.
pub proof fn lemma_xroot_cand(a: AbsState, d: XDrv, t: u8, wr: bool) -> (x: nat)
    requires
        xdec_pre(a, d, t, wr),
        d.s.root_exposed,
        !rx(a),
    ensures
        xcroot(a, d, x),
{
    lemma_xexr_get(a, d);
    choose|x: nat| #[trigger] xcroot(a, d, x)
}

/// No main candidate in the code, none among the watched tags.
pub proof fn lemma_xdec_mcand_none(a: AbsState, d: XDrv, t: u8, wr: bool)
    requires
        xdec_pre(a, d, t, wr),
    ensures
        !d.s.root_exposed ==> ((xmcands(d, t, wr) == 0u8) == (forall|c: nat|
            !#[trigger] sw_mcand(a, xset2(a, d), xown_set(a, d, t), wr, c))),
        xmcands(d, t, wr) < 64,
{
    let own = xown_set(a, d, t);
    let ss = xset2(a, d);
    lemma_kcands_j(d.s, wr, 0);
    lemma_xdec_main_lt(a, d);
    let m = xmcands(d, t, wr);
    assert(m < 64) by {
        lemma_and_lt2(xcands(d, t, wr), xmain(d.s));
    }
    if !d.s.root_exposed {
        if m != 0u8 {
            let j = lemma_kbit_some(m);
            assert(kslot(d.s, j).chosen) by {
                lemma_and_bit_chosen(a, d, t, wr, j);
            }
            lemma_xdec_mcand(a, d, t, wr, j);
            let c = lemma_xscand_get(a, d, t, wr, j);
            assert(sw_mcand(a, ss, own, wr, c));
        } else {
            assert forall|c: nat| !#[trigger] sw_mcand(a, ss, own, wr, c) by {
                if sw_mcand(a, ss, own, wr, c) {
                    let j = lemma_xset2_get(a, d, t, wr, c);
                    assert(j < 6);
                    lemma_xstands(a, d, t, c, j);
                    lemma_xdec_mcand(a, d, t, wr, j);
                    lemma_kbit_nonzero(m, j);
                    assert(m & kbit(j) == 0u8) by {
                        lemma_kbit_nonzero(0u8, j);
                    }
                }
            }
        }
    }
}

/// `xmain` is below 64.
pub proof fn lemma_xdec_main_lt(a: AbsState, d: XDrv)
    ensures
        xmain(d.s) < 64,
{
    lemma_m6_bit6(d.s.w.chosen, d.s.t.chosen, d.s.e1.chosen, d.s.e2.chosen, d.s.e3.chosen,
        d.s.e4.chosen);
    lemma_ktree_slots_j(d.s, 0, 0);
}

pub proof fn lemma_and_lt2(x: u8, y: u8)
    requires
        y < 64,
    ensures
        x & y < 64,
{
    assert(x & y < 64) by (bit_vector)
        requires
            y < 64,
    ;
}

/// A bit of the main candidates is a filled slot.
pub proof fn lemma_and_bit_chosen(a: AbsState, d: XDrv, t: u8, wr: bool, j: int)
    requires
        0 <= j < 6,
        xmcands(d, t, wr) & kbit(j) != 0u8,
    ensures
        kslot(d.s, j).chosen,
{
    lemma_andnot_bits6(xcands(d, t, wr), xmain(d.s), j);
    lemma_andnot_bits6(kcands(d.s, wr), xown(d, t), j);
    lemma_kcands_j(d.s, wr, j);
}

/// Every main candidate of the code is older than the source tree's root, among the watched
/// tags.
pub proof fn lemma_xdec_older(a: AbsState, d: XDrv, t: u8, wr: bool)
    requires
        xdec_pre(a, d, t, wr),
        t != 0,
        !d.s.root_exposed,
    ensures
        (xmcands(d, t, wr) & xolder(d, t) == 0u8) == (forall|c: nat|
            #[trigger] sw_mcand(a, xset2(a, d), xown_set(a, d, t), wr, c) ==> c > d.roots[t as int]),
{
    lemma_xstr_get(a, d);
    let own = xown_set(a, d, t);
    let ss = xset2(a, d);
    let r = d.roots[t as int];
    let m = xmcands(d, t, wr);
    let o = xolder(d, t);
    assert(xroot_ok(a, d, t as int));
    lemma_xdec_mcand_none(a, d, t, wr);
    lemma_and_lt2(o, m);
    assert(m & o < 64) by {
        lemma_and_lt2(o, m);
        assert(m & o == o & m) by (bit_vector);
    }
    if m & o != 0u8 {
        let j = lemma_kbit_some(m & o);
        lemma_andnot_bits6(m, o, j);
        lemma_and_bit_chosen(a, d, t, wr, j);
        lemma_xdec_mcand(a, d, t, wr, j);
        assert(xolder_ok(a, d, t as int, j));
        let c = lemma_xscand_get(a, d, t, wr, j);
        lemma_xstands(a, d, t, c, j);
        assert(sw_mcand(a, ss, own, wr, c) && !(c > r));
    } else {
        assert forall|c: nat| #[trigger] sw_mcand(a, ss, own, wr, c) implies c > r by {
            let j = lemma_xset2_get(a, d, t, wr, c);
            assert(j < 6);
            lemma_xstands(a, d, t, c, j);
            lemma_xdec_mcand(a, d, t, wr, j);
            lemma_andnot_bits6(m, o, j);
            lemma_kbit_nonzero(0u8, j);
            assert(xolder_ok(a, d, t as int, j));
            assert(a.nodes[c].main);
            assert(!a.nodes[r].main);
            assert(c != r);
        }
    }
}

/// The slots above every main candidate (`main_local`), outside the `Cell` slots, are the
/// watched tags above every candidate of the allocation's tree.
pub proof fn lemma_xdec_local(a: AbsState, d: XDrv, t: u8, wr: bool, i: int)
    requires
        xdec_pre(a, d, t, wr),
        0 <= i < 6,
        kslot(d.s, i).chosen,
        d.s.cell & kbit(i) == 0u8,
    ensures
        (kwild_local(d.s, wr, xown(d, t)) & kbit(i) != 0u8) == sw_main_local(a, xset2(a, d),
            xown_set(a, d, t), wr, d.hold[i]),
{
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    assert(xslot_ok(a, d, i));
    let own = xown_set(a, d, t);
    let ss = xset2(a, d);
    let h = d.hold[i];
    let m = xmcands(d, t, wr);
    let all = kpaths_all(d.s, m);
    lemma_xdec_main(a, d, i);
    lemma_xdec_own(a, d, t, i);
    lemma_xstands(a, d, t, h, i);
    lemma_kpaths_all_j(d.s, m, i);
    lemma_andnot_bits6(all & xmain(d.s), xown(d, t), i);
    lemma_andnot_bits6(all, xmain(d.s), i);
    lemma_kbit_nonzero(0u8, i);
    assert(kwild_local(d.s, wr, xown(d, t)) == (if d.s.root_exposed {
        0u8
    } else {
        all & xmain(d.s) & !xown(d, t)
    }));
    if d.s.root_exposed {
        if !rx(a) {
            let x = lemma_xroot_cand(a, d, t, wr);
            lemma_xcroot_cand(a, d, t, wr, x);
            assert(!a.nodes[x].ancestors.contains(h));
        }
        assert(!sw_main_local(a, ss, own, wr, h));
    } else {
        assert(!rx(a));
        let pall = forall|j: int| 0 <= j < 6 && #[trigger] (m & kbit(j)) != 0u8 ==> kslot(d.s, j).anc
            & kbit(i) != 0u8;
        let tall = forall|c: nat| #[trigger] sw_mcand(a, ss, own, wr, c) ==> a.nodes[
            c].ancestors.contains(h);
        assert(pall == tall) by {
            if pall {
                assert forall|c: nat| #[trigger] sw_mcand(a, ss, own, wr, c) implies a.nodes[
                    c].ancestors.contains(h) by {
                    let j = lemma_xset2_get(a, d, t, wr, c);
                    assert(j < 6);
                    lemma_xstands(a, d, t, c, j);
                    lemma_xdec_mcand(a, d, t, wr, j);
                }
            }
            if tall {
                assert forall|j: int| 0 <= j < 6 && #[trigger] (m & kbit(j)) != 0u8 implies kslot(
                    d.s, j).anc & kbit(i) != 0u8 by {
                    lemma_and_bit_chosen(a, d, t, wr, j);
                    lemma_xdec_mcand(a, d, t, wr, j);
                    let c = lemma_xscand_get(a, d, t, wr, j);
                    lemma_xstands(a, d, t, c, j);
                }
            }
        }
        if a.nodes[h].main {
            assert(!own.contains(h));
        }
    }
}

/// A `Cell` slot above every main candidate makes every main candidate younger than the source
/// tree's root when it is.
pub proof fn lemma_xdec_local_cell(a: AbsState, d: XDrv, t: u8, wr: bool, i: int)
    requires
        xdec_pre(a, d, t, wr),
        t != 0,
        0 <= i < 6,
        kwild_local(d.s, wr, xown(d, t)) & kbit(i) != 0u8,
        xolder(d, t) & kbit(i) == 0u8,
    ensures
        !d.s.root_exposed,
        xmcands(d, t, wr) & xolder(d, t) == 0u8,
{
    lemma_xstr_get(a, d);
    let m = xmcands(d, t, wr);
    let all = kpaths_all(d.s, m);
    let o = xolder(d, t);
    let r = d.roots[t as int];
    lemma_kbit_nonzero(0u8, i);
    assert(kwild_local(d.s, wr, xown(d, t)) == (if d.s.root_exposed {
        0u8
    } else {
        all & xmain(d.s) & !xown(d, t)
    }));
    assert(!d.s.root_exposed);
    lemma_andnot_bits6(all & xmain(d.s), xown(d, t), i);
    lemma_andnot_bits6(all, xmain(d.s), i);
    lemma_kpaths_all_j(d.s, m, i);
    // The slot is filled: it is in `xmain`.
    assert(kslot(d.s, i).chosen) by {
        lemma_kmasks_j(d.s, i);
        lemma_ktree_slots_j(d.s, 0, i);
    }
    assert(xolder_ok(a, d, t as int, i));
    assert(!(d.hold[i] < r));
    lemma_xdec_mcand_none(a, d, t, wr);
    assert(m & o < 64) by {
        lemma_and_lt2(o, m);
        assert(m & o == o & m) by (bit_vector);
    }
    if m & o != 0u8 {
        let j = lemma_kbit_some(m & o);
        lemma_andnot_bits6(m, o, j);
        lemma_and_bit_chosen(a, d, t, wr, j);
        assert(kslot(d.s, j).anc & kbit(i) != 0u8);
        assert(xanc_ok(a, d, j, i));
        assert(xslot_ok(a, d, j));
        lemma_ti_pair(a, d.hold[j], d.hold[i]);
        assert(xolder_ok(a, d, t as int, j));
    }
}

/// A slot above every main candidate younger than the source tree's root, outside the `Cell`
/// slots.
pub proof fn lemma_xdec_above(a: AbsState, d: XDrv, t: u8, wr: bool)
    requires
        xdec_pre(a, d, t, wr),
        t != 0,
    ensures
        ((kwild_local(d.s, wr, xown(d, t)) & !d.s.cell) & (!xolder(d, t) & 63u8) != 0u8) == (
        exists|u: nat|
            #[trigger] sw_main_local(a, xset2(a, d), xown_set(a, d, t), wr, u) && u > d.roots[
                t as int]),
{
    lemma_xstr_get(a, d);
    let own = xown_set(a, d, t);
    let ss = xset2(a, d);
    let r = d.roots[t as int];
    let l = kwild_local(d.s, wr, xown(d, t));
    let lc = l & !d.s.cell;
    let o = xolder(d, t);
    let ab = !o & 63u8;
    assert(xroot_ok(a, d, t as int));
    assert(!o & 63u8 < 64u8) by (bit_vector);
    assert(lc & ab < 64) by {
        lemma_and_lt2(lc, ab);
    }
    if lc & ab != 0u8 {
        let i = lemma_kbit_some(lc & ab);
        lemma_andnot_bits6(lc, ab, i);
        lemma_andnot_bits6(l, d.s.cell, i);
        // A bit of `main_local` is a filled slot of the allocation's tree.
        assert(kslot(d.s, i).chosen) by {
            let m = xmcands(d, t, wr);
            let all = kpaths_all(d.s, m);
            lemma_andnot_bits6(all & xmain(d.s), xown(d, t), i);
            lemma_andnot_bits6(all, xmain(d.s), i);
            lemma_kmasks_j(d.s, i);
            lemma_ktree_slots_j(d.s, 0, i);
            lemma_kbit_nonzero(0u8, i);
        }
        lemma_xdec_local(a, d, t, wr, i);
        assert(xolder_ok(a, d, t as int, i));
        assert(xslot_ok(a, d, i));
        lemma_andnot_bits6(63u8, o, i);
        assert((!o & 63u8) == (63u8 & !o)) by (bit_vector);
        lemma_and6_bit(63u8, 63u8, 63u8, 63u8, 63u8, 63u8, kbit(i));
        let h = d.hold[i];
        assert(a.nodes[h].main);
        assert(h != r);
        assert(sw_main_local(a, ss, own, wr, h) && h > r);
    } else {
        if exists|u: nat| #[trigger] sw_main_local(a, ss, own, wr, u) && u > r {
            let u = choose|u: nat| #[trigger] sw_main_local(a, ss, own, wr, u) && u > r;
            // A tag above every candidate is not a `Cell`: a slot's tag.
            assert(!xcexp(a, d, u) && !xcroot(a, d, u));
            let i = lemma_xset_get(d, u);
            assert(xslot_ok(a, d, i));
            lemma_xdec_local(a, d, t, wr, i);
            assert(xolder_ok(a, d, t as int, i));
            lemma_andnot_bits6(63u8, o, i);
            assert((!o & 63u8) == (63u8 & !o)) by (bit_vector);
            lemma_and6_bit(63u8, 63u8, 63u8, 63u8, 63u8, 63u8, kbit(i));
            lemma_andnot_bits6(l, d.s.cell, i);
            lemma_andnot_bits6(lc, ab, i);
            lemma_kbit_nonzero(lc & ab, i);
        }
    }
}

/// The slots above some candidate (`watched_paths_any`).
pub proof fn lemma_xdec_any(a: AbsState, d: XDrv, t: u8, wr: bool, i: int)
    requires
        xdec_pre(a, d, t, wr),
        0 <= i < 6,
        kslot(d.s, i).chosen,
    ensures
        (kpaths_any(d.s, xcands(d, t, wr)) & kbit(i) != 0u8) == sw_any(a, xset2(a, d), xown_set(a,
            d, t), wr, d.hold[i]),
{
    lemma_xstr_get(a, d);
    let own = xown_set(a, d, t);
    let ss = xset2(a, d);
    let h = d.hold[i];
    let c0 = xcands(d, t, wr);
    lemma_kpaths_any_j(d.s, c0, i);
    if kpaths_any(d.s, c0) & kbit(i) != 0u8 {
        let j = choose|j: int|
            0 <= j < 6 && #[trigger] (c0 & kbit(j)) != 0u8 && kslot(d.s, j).anc & kbit(i) != 0u8;
        assert(kslot(d.s, j).chosen) by {
            lemma_andnot_bits6(kcands(d.s, wr), xown(d, t), j);
            lemma_kcands_j(d.s, wr, j);
        }
        lemma_xdec_mcand(a, d, t, wr, j);
        let c = lemma_xscand_get(a, d, t, wr, j);
        lemma_xstands(a, d, t, c, j);
        assert(sw_cand(a, ss, own, wr, c) && a.nodes[c].ancestors.contains(h));
    }
    if sw_any(a, ss, own, wr, h) {
        let c = choose|c: nat| #[trigger] sw_cand(a, ss, own, wr, c) && a.nodes[
            c].ancestors.contains(h);
        let j = lemma_xset2_get(a, d, t, wr, c);
        if j == 6 {
            assert(!a.nodes[c].ancestors.contains(h));
        } else {
            lemma_xstands(a, d, t, c, j);
            lemma_xdec_mcand(a, d, t, wr, j);
            assert((c0 & kbit(j)) != 0u8 && kslot(d.s, j).anc & kbit(i) != 0u8);
        }
    }
}

/// A bit of `chosen & !own & !local & (!any | above)`.
pub proof fn lemma_foreign_bit(c: u8, o: u8, l: u8, y: u8, z: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        ((c & !o & !l & (!y | z)) & kbit(j) != 0u8) == (c & kbit(j) != 0u8 && o & kbit(j) == 0u8
            && l & kbit(j) == 0u8 && (y & kbit(j) == 0u8 || z & kbit(j) != 0u8)),
{
    let b = kbit(j);
    assert(((c & !o & !l & (!y | z)) & b != 0u8) == (c & b != 0u8 && o & b == 0u8 && l & b == 0u8
        && (y & b == 0u8 || z & b != 0u8))) by (bit_vector)
        requires
            b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
    ;
}

/// The slots foreign to the wildcard access, outside the `Cell` slots, are the watched tags the
/// tree makes foreign.
pub proof fn lemma_xdec_foreign(a: AbsState, d: XDrv, t: u8, wr: bool, i: int)
    requires
        xdec_pre(a, d, t, wr),
        0 <= i < 6,
        kslot(d.s, i).chosen,
        d.s.cell & kbit(i) == 0u8,
    ensures
        (kwild_foreign(d.s, wr, xown(d, t), xolder(d, t), t != 0) & kbit(i) != 0u8) == sw_foreign(a,
            xset2(a, d), xown_set(a, d, t), xroot(d, t), wr, d.hold[i]),
{
    lemma_xstr_get(a, d);
    assert(xslot_ok(a, d, i));
    let own = xown_set(a, d, t);
    let h = d.hold[i];
    let l = kwild_local(d.s, wr, xown(d, t));
    let y = kpaths_any(d.s, xcands(d, t, wr));
    let z = if t != 0 { !xolder(d, t) & 63u8 } else { 0u8 };
    assert(kwild_foreign(d.s, wr, xown(d, t), xolder(d, t), t != 0) == kchosen(d.s) & !xown(d, t)
        & !l & (!y | z));
    lemma_foreign_bit(kchosen(d.s), xown(d, t), l, y, z, i);
    lemma_kmasks_j(d.s, i);
    lemma_xdec_own(a, d, t, i);
    lemma_xdec_local(a, d, t, wr, i);
    lemma_xdec_any(a, d, t, wr, i);
    lemma_xstands(a, d, t, h, i);
    if t != 0 {
        let r = d.roots[t as int];
        let o = xolder(d, t);
        assert(xolder_ok(a, d, t as int, i));
        lemma_andnot_bits6(63u8, o, i);
        assert((!o & 63u8) == (63u8 & !o)) by (bit_vector);
        lemma_and6_bit(63u8, 63u8, 63u8, 63u8, 63u8, 63u8, kbit(i));
        if h == r {
            reveal(ti);
            assert(xroot_ok(a, d, t as int));
            assert(a.nodes[r].ancestors.contains(r));
            assert(own.contains(h));
        }
    } else {
        lemma_kbit_nonzero(0u8, i);
    }
}

/// The premises of theorem 11 for the watched tags.
pub proof fn lemma_xdec_thm11_pre(a: AbsState, d: XDrv, t: u8, wr: bool)
    requires
        xdec_pre(a, d, t, wr),
    ensures
        ti(a),
        root_ok(a),
        exposed_in(a, xset2(a, d)),
        !xset2(a, d).contains(0nat),
        forall|v: nat| #[trigger] xown_set(a, d, t).contains(v) ==> !a.nodes[v].main,
        rx(a) ==> d.s.root_exposed,
        xset(d).subset_of(xset2(a, d)),
{
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    let ss = xset2(a, d);
    assert(exposed_in(a, ss)) by {
        assert forall|x: nat| x < a.count && #[trigger] a.nodes[x].exposed implies x == 0
            || ss.contains(x) by {}
    }
    assert(root_ok(a));
    if xany(d, 0nat) {
        let j = lemma_xset_get(d, 0nat);
        assert(xslot_ok(a, d, j));
    }
    assert(!a.nodes[0nat].cell) by {
        reveal(ti);
        assert(node_ok(a.nodes[0nat]));
    }
    lemma_xown_nonmain(a, d, t);
}

/// Theorem 15 (the code's wildcard decision). In a state of the code related to the tree's
/// (theorem 14), take a wildcard access: through a pointer created from an integer (`t = 0`) or
/// from wildcard tree `t`. If the code does not give up (`many_exposed`, `unknown_exposed` and the
/// `maybe_disabled` flag of an exposed slot outside the source tree are clear) and the exposed
/// slots outside the source tree have the tree's candidacy, then the code's decision is the
/// tree's, on the watched tags (the slots' tags and the exposed `Cell`s recorded in a slot's
/// `cexposed` or as the root): it reports `NOT_EXPOSED` exactly when the slots see undefined
/// behavior, which the tree then sees too; when it proceeds and the tree sees undefined behavior,
/// the only witness is a tag no slot holds (theorem 11's exception, decided by the instance whose
/// `W` holds it); and otherwise each slot that holds no `Cell` sees a local access, a foreign one,
/// or none, exactly as its tag does (a `Cell` slot sees no access, nor does its tag).
pub proof fn theorem_kwild(a: AbsState, d: XDrv, t: u8, wr: bool)
    requires
        xdec_pre(a, d, t, wr),
    ensures
        ({
            let own = xown_set(a, d, t);
            let root = xroot(d, t);
            let pre = kwild_pre(d.s, wr, xown(d, t), xolder(d, t), t != 0);
            &&& pre == WATCHED_OK || pre == WATCHED_NOT_EXPOSED
            &&& (pre == WATCHED_NOT_EXPOSED) == sw_ub(a, xset2(a, d), own, root, wr)
            &&& pre == WATCHED_NOT_EXPOSED ==> wild_ub(a, own, root, wr)
            &&& pre == WATCHED_OK && wild_ub(a, own, root, wr) ==> root is Some && exists|u: nat|
                !xset(d).contains(u) && #[trigger] wmain_local(a, own, u, wr) && u > root->Some_0
            &&& pre == WATCHED_OK && !wild_ub(a, own, root, wr) ==> forall|j: int|
                0 <= j < 6 && #[trigger] kslot(d.s, j).chosen && d.s.cell & kbit(j) == 0u8 ==> {
                    &&& (kwild_local(d.s, wr, xown(d, t)) & kbit(j) != 0u8) == wild_access(a, own,
                        root, wr).1.contains(d.hold[j])
                    &&& (kwild_foreign(d.s, wr, xown(d, t), xolder(d, t), t != 0) & kbit(j)
                        != 0u8) == wild_access(a, own, root, wr).2.contains(d.hold[j])
                }
        }),
{
    let own = xown_set(a, d, t);
    let root = xroot(d, t);
    let ss = xset2(a, d);
    lemma_xdec_thm11_pre(a, d, t, wr);
    theorem_wild_slots(a, ss, own, root, wr);
    lemma_xdec_mcand_none(a, d, t, wr);
    let pre = kwild_pre(d.s, wr, xown(d, t), xolder(d, t), t != 0);
    let m = xmcands(d, t, wr);
    assert(m == (kcands(d.s, wr) & !xown(d, t)) & xmain(d.s));
    let l = kwild_local(d.s, wr, xown(d, t));
    let ab = if t != 0 { !xolder(d, t) & 63u8 } else { 0u8 };
    // The code's three reasons for `NOT_EXPOSED` are the slots' (`sw_ub`); a `Cell` slot in the
    // third makes the second hold.
    let c1 = m == 0u8 && !d.s.root_exposed;
    let c2 = t != 0 && !d.s.root_exposed && m & xolder(d, t) == 0u8;
    let c3 = l & ab != 0u8;
    let c3n = (l & !d.s.cell) & ab != 0u8;
    assert(pre == (if c1 || c2 || c3 { WATCHED_NOT_EXPOSED } else { WATCHED_OK }));
    // The root, or a `Cell` recorded as it.
    if d.s.root_exposed && !rx(a) {
        let x = lemma_xroot_cand(a, d, t, wr);
        lemma_xcroot_cand(a, d, t, wr, x);
    }
    assert(c1 == (!rx(a) && forall|c: nat| !#[trigger] sw_mcand(a, ss, own, wr, c)));
    if t != 0 {
        if !d.s.root_exposed {
            lemma_xdec_older(a, d, t, wr);
        } else if !rx(a) {
            let x = lemma_xroot_cand(a, d, t, wr);
            lemma_xcroot_cand(a, d, t, wr, x);
            assert(sw_mcand(a, ss, own, wr, x) && !(x > d.roots[t as int]));
        }
        lemma_xdec_above(a, d, t, wr);
        let o = xolder(d, t);
        assert(c3n ==> c3) by {
            let cc = d.s.cell;
            assert((l & !cc) & ab != 0u8 ==> l & ab != 0u8) by (bit_vector);
        }
        if c3 && !c3n {
            assert(!o & 63u8 < 64u8) by (bit_vector);
            lemma_and_lt2(l, ab);
            let i = lemma_kbit_some(l & ab);
            lemma_andnot_bits6(l, ab, i);
            lemma_andnot_bits6(63u8, o, i);
            assert((!o & 63u8) == (63u8 & !o)) by (bit_vector);
            lemma_and6_bit(63u8, 63u8, 63u8, 63u8, 63u8, 63u8, kbit(i));
            lemma_xdec_local_cell(a, d, t, wr, i);
        }
    } else {
        assert(0u8 & l == 0u8) by (bit_vector);
        assert(l & 0u8 == 0u8) by (bit_vector);
    }
    assert((c1 || c2 || c3) == sw_ub(a, ss, own, root, wr));
    if pre == WATCHED_OK && !wild_ub(a, own, root, wr) {
        assert forall|j: int|
            0 <= j < 6 && #[trigger] kslot(d.s, j).chosen && d.s.cell & kbit(j) == 0u8 implies {
            &&& (kwild_local(d.s, wr, xown(d, t)) & kbit(j) != 0u8) == wild_access(a, own, root,
                wr).1.contains(d.hold[j])
            &&& (kwild_foreign(d.s, wr, xown(d, t), xolder(d, t), t != 0) & kbit(j) != 0u8)
                == wild_access(a, own, root, wr).2.contains(d.hold[j])
        } by {
            lemma_xstands(a, d, t, d.hold[j], j);
            lemma_xdec_local(a, d, t, wr, j);
            lemma_xdec_foreign(a, d, t, wr, j);
        }
    }
    if pre == WATCHED_OK && wild_ub(a, own, root, wr) {
        let u = choose|u: nat|
            !ss.contains(u) && #[trigger] wmain_local(a, own, u, wr) && u > root->Some_0;
        assert(!xset(d).contains(u));
    }
}

} // verus!
