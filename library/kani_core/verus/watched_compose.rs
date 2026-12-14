// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Parts B and C of the proof that the watched-tag monitor's code (`watched_impl.rs`, Part A)
//! implements the watched monitor of `watched_monitor.rs`.
//!
//! Part B: a slot's fields encode the tree node of its tag, and `watched_slot_check`,
//! `watched_slot_step`, `watched_slot_fill` and `watched_slot_unprotect` are Miri's transitions
//! of that node.
//!
//! Part C: the view of the slots `W` and `T` is the watched monitor that watches `W`'s tag as
//! `w` and `T`'s as `t`, and the view of `T` and `W` the one that watches them the other way
//! round. Each event steps both views as the watched monitor steps, and the code's verdict is
//! the first view's verdict, on every prefix the tree accepts, in runs without pointers created
//! from integers (pointers may be exposed).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::*;

verus! {

// =============================================================================================
// Part B. A slot is a tag
// =============================================================================================

/// The permission a slot encodes: not valid is Disabled; valid and frozen is Frozen; valid,
/// active and not frozen is Active; otherwise Reserved.
pub open spec fn slot_perm(x: WatchedSlot) -> Perm {
    if !x.valid {
        Perm::Disabled
    } else if x.frozen {
        Perm::Frozen
    } else if x.active {
        Perm::Active
    } else {
        Perm::Reserved { conflicted: x.conflicted, interior: x.interior }
    }
}

/// The tag a slot follows, as the watched monitor's node. A slot never holds a `Cell` tag.
pub open spec fn slot_node(x: WatchedSlot) -> WNode {
    WNode {
        perm: slot_perm(x),
        protected: x.protected,
        strong: x.strong,
        initialized: x.initialized,
        cell: false,
    }
}

/// The encoding's invariants of a filled slot.
pub open spec fn slot_ok(x: WatchedSlot) -> bool {
    &&& wn_ok(slot_node(x))
    &&& x.conflicted ==> x.protected && !x.active && !x.frozen
    &&& x.interior ==> !x.protected
    &&& x.interior && !x.active ==> !x.frozen
}

/// How an access reaches a slot, from the `local` and `foreign` flags the code passes it.
pub open spec fn kind_of(local: bool, foreign: bool) -> K {
    if local {
        K::L
    } else if foreign {
        K::F
    } else {
        K::N
    }
}

/// The codes the checks report as undefined behavior, and as unsupported.
pub open spec fn code_ub(c: u8) -> bool {
    c == WATCHED_INVALIDATED || c == WATCHED_WRITE_FROZEN || c == WATCHED_PROTECTOR
        || c == WATCHED_NOT_EXPOSED || c == WATCHED_PROTECTED_DEALLOC
}

pub open spec fn code_unsup(c: u8) -> bool {
    c == WATCHED_UNKNOWN || c == WATCHED_UNKNOWN_EXPOSED || c == WATCHED_UNKNOWN_WILDCARD
        || c == WATCHED_UNKNOWN_MANY_EXPOSED
}

/// `watched_slot_check` accepts exactly the accesses Miri's transition of the slot's tag
/// accepts, and rejects the others as undefined behavior.
pub proof fn lemma_slot_check(x: WatchedSlot, local: bool, foreign: bool, wr: bool)
    requires
        slot_ok(x),
        !(local && foreign),
    ensures
        (check_fn(x, local, foreign, wr) == WATCHED_OK) == (kstep(slot_node(x), kind_of(local,
            foreign), wr) is Some),
        check_fn(x, local, foreign, wr) != WATCHED_OK ==> code_ub(check_fn(x, local, foreign, wr)),
{
}

/// `watched_slot_step` is Miri's transition of the slot's tag, and keeps the invariants.
pub proof fn lemma_slot_step(x: WatchedSlot, local: bool, foreign: bool, wr: bool)
    requires
        slot_ok(x),
        !(local && foreign),
        check_fn(x, local, foreign, wr) == WATCHED_OK,
    ensures
        kstep(slot_node(x), kind_of(local, foreign), wr) == Some(slot_node(step_fn(x, local,
            foreign, wr))),
        slot_ok(step_fn(x, local, foreign, wr)),
{
}

/// A slot no access reaches does not change.
pub proof fn lemma_slot_none(x: WatchedSlot, wr: bool)
    ensures
        step_fn(x, false, false, wr) == x,
        check_fn(x, false, false, wr) == WATCHED_OK,
{
}

/// The fields a step does not change.
pub proof fn lemma_slot_keep(x: WatchedSlot, local: bool, foreign: bool, wr: bool)
    ensures ({
        let y = step_fn(x, local, foreign, wr);
        &&& y.chosen == x.chosen && y.anc == x.anc && y.tree == x.tree
        &&& y.protected == x.protected && y.strong == x.strong && y.interior == x.interior
        &&& y.exposed == x.exposed && y.since_write == x.since_write && y.after_write
            == x.after_write
    }),
{
}

/// The interior-mutable flag of a new reference (`nb_plan`'s `interior`).
pub open spec fn g_interior(g: Retag) -> bool {
    let cellish = if g.covers { g.in_cell } else { !g.freeze };
    !g.is_shared && cellish && !g.is_protected
}

/// `watched_slot_fill` gives the slot the state of the new tag (`new_wnode`).
pub proof fn lemma_slot_fill(x: WatchedSlot, g: Retag, anc: u8, tree: u8, after: bool)
    requires
        !new_is_cell(g),
    ensures ({
        let y = fill_fn(x, true, anc, tree, g.covers, g_interior(g), g.is_shared,
            g.is_protected, g.is_strong, after);
        &&& slot_node(y) == new_wnode(g)
        &&& slot_ok(y)
        &&& y.chosen && y.anc == anc && y.tree == tree && !y.exposed
        &&& y.protected == g.is_protected
    }),
{
    reveal(fill_fn);
}

/// Without `pick`, `watched_slot_fill` does not change the slot.
pub proof fn lemma_slot_nofill(x: WatchedSlot, anc: u8, tree: u8, covers: bool, interior: bool,
    is_shared: bool, is_protected: bool, is_strong: bool, after: bool)
    ensures
        fill_fn(x, false, anc, tree, covers, interior, is_shared, is_protected, is_strong, after)
            == x,
{
    reveal(fill_fn);
}

/// `watched_slot_unprotect` is Miri's `unprotect`.
pub proof fn lemma_slot_unprotect(x: WatchedSlot)
    requires
        slot_ok(x),
    ensures
        slot_node(unprotect_fn(x, true)) == w_unprotect(slot_node(x)),
        slot_ok(unprotect_fn(x, true)),
        unprotect_fn(x, false) == x,
{
}

/// The summary of a protected slot: what its protector end access is.
pub open spec fn slot_summ(x: WatchedSlot) -> Summ {
    if slot_perm(x) == Perm::Active {
        Summ::Written
    } else if x.initialized {
        Summ::Read
    } else {
        Summ::Nothing
    }
}

/// The summary follows the accesses as the watched monitor's `t_after` does.
pub proof fn lemma_slot_summ(x: WatchedSlot, local: bool, foreign: bool, wr: bool)
    requires
        slot_ok(x),
        x.protected,
        !(local && foreign),
        check_fn(x, local, foreign, wr) == WATCHED_OK,
    ensures
        slot_summ(step_fn(x, local, foreign, wr)) == (if local {
            summ_step(slot_summ(x), wr)
        } else {
            slot_summ(x)
        }),
{
}

/// The summary is exact (`summ_ok`).
pub proof fn lemma_slot_summ_ok(x: WatchedSlot)
    requires
        slot_ok(x),
        x.protected,
    ensures
        summ_ok(slot_summ(x), slot_node(x)),
{
}

// =============================================================================================
// Runs without pointers created from integers: the watched monitor is exact
// =============================================================================================

/// No pointer of the event was created from an integer.
pub open spec fn no_int_ev(ev: TEv) -> bool {
    match ev {
        TEv::Retag(p, _) => !(p is Int),
        TEv::Access(p, _) => !(p is Int),
        TEv::EndProt(_) => true,
        TEv::Dealloc(p) => !(p is Int),
        TEv::Expose(p) => !(p is Int),
    }
}

pub open spec fn no_int(evs: Seq<TEv>) -> bool {
    forall|i: int| 0 <= i < evs.len() ==> #[trigger] no_int_ev(evs[i])
}

/// The driver has no wildcard bits, and its `w` and `t` are in the allocation's own tree.
pub open spec fn no_wild(d: WDrv) -> bool {
    &&& forall|i: int| 0 <= i < d.bits.len() ==> !(#[trigger] d.bits[i]).wild
    &&& d.m.w_main
    &&& d.m.t is Open ==> d.m.t->Open_1
}

pub proof fn lemma_no_wild_access(m: WMon, p: WPtr, wr: bool)
    requires
        m.w_main,
        m.t is Open ==> m.t->Open_1,
        p is Bits ==> !p->Bits_0.wild,
        !(p is Int),
        wm_access(m, p, wr) is Ok,
    ensures
        wm_access(m, p, wr)->Ok_0.w_main,
        wm_access(m, p, wr)->Ok_0.t is Open ==> wm_access(m, p, wr)->Ok_0.t->Open_1,
        (wm_access(m, p, wr)->Ok_0.w is None) == (m.w is None),
        (wm_access(m, p, wr)->Ok_0.t is NotYet) == (m.t is NotYet),
{
}

/// A driver step without pointers created from integers keeps `no_wild`.
pub proof fn lemma_no_wild_step(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, d: WDrv,
    ev: TEv)
    requires
        no_wild(d),
        no_int_ev(ev),
        drv_step(pw, pt, d, ev) is Ok,
    ensures
        no_wild(drv_step(pw, pt, d, ev)->Ok_0),
{
    match ev {
        TEv::Retag(p, g) => {
            lemma_drv_retag(pw, pt, d, p, g);
            let n = d.bits.len();
            let m1 = if g.covers && !new_is_cell(g) {
                wm_access(d.m, wptr(d, p), false)->Ok_0
            } else {
                d.m
            };
            if g.covers && !new_is_cell(g) {
                if wptr(d, p) is Bits {
                    assert(!wptr(d, p)->Bits_0.wild);
                }
                lemma_no_wild_access(d.m, wptr(d, p), false);
            }
            let d1 = WDrv { m: m1, ..d };
            let e = drv_new(pw(n), pt(n), d1, p, g);
            assert(drv_step(pw, pt, d, ev)->Ok_0 == e);
            if wptr(d1, p) is Bits {
                let pb = wptr(d1, p)->Bits_0;
                assert(!pb.wild);
                assert forall|i: int| 0 <= i < e.bits.len() implies !(
                    #[trigger] e.bits[i]).wild by {
                    if i < d.bits.len() {
                        assert(e.bits[i] == d.bits[i]);
                    }
                }
            }
        },
        TEv::Access(p, wr) => {
            if wptr(d, p) is Bits {
                assert(!wptr(d, p)->Bits_0.wild);
            }
            lemma_no_wild_access(d.m, wptr(d, p), wr);
        },
        TEv::EndProt(t) => {},
        TEv::Dealloc(p) => {
            if wptr(d, p) is Bits {
                assert(!wptr(d, p)->Bits_0.wild);
            }
            if wm_access(d.m, wptr(d, p), true) is Ok {
                lemma_no_wild_access(d.m, wptr(d, p), true);
            }
        },
        TEv::Expose(p) => {},
    }
}

pub proof fn lemma_no_wild_run(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, evs: Seq<TEv>)
    requires
        no_int(evs),
        drv_ok(pw, pt, evs),
    ensures
        no_wild(drv_run(pw, pt, evs)->Ok_0),
    decreases evs.len(),
{
    if evs.len() > 0 {
        let pre = evs.drop_last();
        assert(no_int(pre)) by {
            assert forall|i: int| 0 <= i < pre.len() implies #[trigger] no_int_ev(pre[i]) by {
                assert(pre[i] == evs[i]);
            }
        }
        lemma_drv_prefix(pw, pt, evs);
        lemma_no_wild_run(pw, pt, pre);
        assert(no_int_ev(evs[evs.len() - 1]));
        lemma_no_wild_step(pw, pt, drv_run(pw, pt, pre)->Ok_0, evs.last());
    } else {
        assert(drv_init(pw, pt).bits[0].wild == false);
    }
}

/// Without wildcard bits, the driver fails as unsupported only where the tree does, rejects
/// only what the tree rejects, and accepts what the tree accepts.
pub proof fn lemma_noint_step(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, a: AbsState,
    d: WDrv, ev: TEv)
    requires
        ti(a),
        rel(a, d),
        no_wild(d),
        no_int_ev(ev),
    ensures
        drv_step(pw, pt, d, ev) is Ub ==> tree_step(a, ev) is Ub,
        drv_step(pw, pt, d, ev) is Unsup ==> tree_step(a, ev) is Unsup,
        tree_step(a, ev) is Ok ==> drv_step(pw, pt, d, ev) is Ok,
{
    lemma_sim_step(pw, pt, a, d, ev);
    lemma_rel_basic(a, d);
    match ev {
        TEv::Retag(p, g) => {
            lemma_drv_retag(pw, pt, d, p, g);
            if wptr(d, p) is Bits {
                assert(!wptr(d, p)->Bits_0.wild);
            }
        },
        TEv::Access(p, wr) => {
            if wptr(d, p) is Bits {
                assert(!wptr(d, p)->Bits_0.wild);
            }
        },
        TEv::EndProt(t) => {},
        TEv::Dealloc(p) => {
            if wptr(d, p) is Bits {
                assert(!wptr(d, p)->Bits_0.wild);
            }
        },
        TEv::Expose(p) => {},
    }
}

/// Theorem 3' (exact without pointers created from integers). In a run without pointers
/// created from integers, exposed or not, if the tree semantics accepts it, so does the watched
/// monitor for every choice.
pub proof fn theorem_exact_noint(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool,
    evs: Seq<TEv>)
    requires
        no_int(evs),
    ensures
        tree_ok(evs) ==> drv_ok(pw, pt, evs),
    decreases evs.len(),
{
    if evs.len() > 0 && tree_ok(evs) {
        let pre = evs.drop_last();
        assert(no_int(pre)) by {
            assert forall|i: int| 0 <= i < pre.len() implies #[trigger] no_int_ev(pre[i]) by {
                assert(pre[i] == evs[i]);
            }
        }
        lemma_tree_prefix(evs);
        theorem_exact_noint(pw, pt, pre);
        lemma_sim_run(pw, pt, pre);
        lemma_no_wild_run(pw, pt, pre);
        let a = tree_run(pre)->Ok_0;
        let d = drv_run(pw, pt, pre)->Ok_0;
        assert(no_int_ev(evs[evs.len() - 1]));
        lemma_noint_step(pw, pt, a, d, evs.last());
    }
}

// =============================================================================================
// Part C. The views
// =============================================================================================

/// Bits of the `u8` masks and tags.
pub proof fn lemma_or4(a: u8, b: u8, c: u8, d: u8)
    requires
        a == 0u8 || a == 1u8,
        b == 0u8 || b == 2u8,
        c == 0u8 || c == 4u8,
        d == 0u8 || d == 8u8,
    ensures
        ((a | b | c | d) & 1u8 != 0u8) == (a != 0u8),
        ((a | b | c | d) & 2u8 != 0u8) == (b != 0u8),
        ((a | b | c | d) & 4u8 != 0u8) == (c != 0u8),
        ((a | b | c | d) & 8u8 != 0u8) == (d != 0u8),
        (a | b | c | d) & 15u8 == (a | b | c | d),
{
    assert({
        &&& ((a | b | c | d) & 1u8 != 0u8) == (a != 0u8)
        &&& ((a | b | c | d) & 2u8 != 0u8) == (b != 0u8)
        &&& ((a | b | c | d) & 4u8 != 0u8) == (c != 0u8)
        &&& ((a | b | c | d) & 8u8 != 0u8) == (d != 0u8)
        &&& (a | b | c | d) & 15u8 == (a | b | c | d)
    }) by (bit_vector)
        requires
            a == 0u8 || a == 1u8,
            b == 0u8 || b == 2u8,
            c == 0u8 || c == 4u8,
            d == 0u8 || d == 8u8,
    ;
}

pub proof fn lemma_mask_bits(w: bool, t: bool, e1: bool, e2: bool)
    ensures
        (mask_fn(w, t, e1, e2) & 1u8 != 0u8) == w,
        (mask_fn(w, t, e1, e2) & 2u8 != 0u8) == t,
        (mask_fn(w, t, e1, e2) & 4u8 != 0u8) == e1,
        (mask_fn(w, t, e1, e2) & 8u8 != 0u8) == e2,
        mask_fn(w, t, e1, e2) & 15u8 == mask_fn(w, t, e1, e2),
{
    lemma_or4(if w { 1u8 } else { 0u8 }, if t { 2u8 } else { 0u8 }, if e1 { 4u8 } else { 0u8 },
        if e2 { 8u8 } else { 0u8 });
}

/// The masks `watched_access` passes to `watched_apply` for a known tag.
pub proof fn lemma_acc_bits(tag: u8, c: u8)
    ensures
        ((tag & 15u8) & 1u8 != 0u8) == (tag & 1u8 != 0u8),
        ((tag & 15u8) & 2u8 != 0u8) == (tag & 2u8 != 0u8),
        ((c & !(tag & 15u8) & 15u8) & 1u8 != 0u8) == (c & 1u8 != 0u8 && tag & 1u8 == 0u8),
        ((c & !(tag & 15u8) & 15u8) & 2u8 != 0u8) == (c & 2u8 != 0u8 && tag & 2u8 == 0u8),
{
    assert({
        &&& ((tag & 15u8) & 1u8 != 0u8) == (tag & 1u8 != 0u8)
        &&& ((tag & 15u8) & 2u8 != 0u8) == (tag & 2u8 != 0u8)
        &&& ((c & !(tag & 15u8) & 15u8) & 1u8 != 0u8) == (c & 1u8 != 0u8 && tag & 1u8 == 0u8)
        &&& ((c & !(tag & 15u8) & 15u8) & 2u8 != 0u8) == (c & 2u8 != 0u8 && tag & 2u8 == 0u8)
    }) by (bit_vector);
}

pub open spec fn wview(x: WatchedSlot) -> Option<WNode> {
    if x.chosen {
        Some(slot_node(x))
    } else {
        None
    }
}

pub open spec fn tview(x: WatchedSlot) -> TSlot {
    if !x.chosen {
        TSlot::NotYet
    } else if x.protected {
        TSlot::Open(slot_summ(x), x.tree == 0)
    } else {
        TSlot::Closed
    }
}

/// Some pointer into the tracked allocation was exposed.
pub open spec fn iexposed(s: WatchedState) -> bool {
    s.root_exposed || s.unknown_exposed || s.many_exposed || s.w.exposed || s.t.exposed
        || s.e1.exposed || s.e2.exposed
}

/// The watched monitor that watches `W`'s tag as `w` and `T`'s as `t`.
pub open spec fn view_wt(s: WatchedState) -> WMon {
    WMon {
        w: wview(s.w),
        w_main: s.w.tree == 0,
        w_under_t: s.w.anc & 2u8 != 0u8,
        t: tview(s.t),
        exposed: iexposed(s),
    }
}

/// The watched monitor that watches `T`'s tag as `w` and `W`'s as `t`.
pub open spec fn view_tw(s: WatchedState) -> WMon {
    WMon {
        w: wview(s.t),
        w_main: s.t.tree == 0,
        w_under_t: s.t.anc & 1u8 != 0u8,
        t: tview(s.w),
        exposed: iexposed(s),
    }
}

/// The bits a tag carries for the view that watches slot bit `a` as `w` and `b` as `t`.
pub open spec fn bits_of(tag: u8, a: u8, b: u8) -> WBits {
    WBits { w: tag & a != 0u8, t: tag & b != 0u8, wild: false }
}

/// The code's run: its state, the tag it returned for each tag of the tree (in creation
/// order), and whether the retag that created it filled `W`, `T`.
pub struct IDrv {
    pub s: WatchedState,
    pub tags: Seq<u8>,
    pub fw: Seq<bool>,
    pub ft: Seq<bool>,
}

/// The tag the instrumentation passes for a pointer of an event.
pub open spec fn itag(d: IDrv, p: TPtr) -> u8 {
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

/// A slot's invariants: filled, it encodes a tag of the allocation's own tree and is its own
/// ancestor; empty, every field is false or 0.
pub open spec fn slot_inv(x: WatchedSlot, own: u8) -> bool {
    if x.chosen {
        slot_ok(x) && x.anc & own != 0u8 && x.tree == 0
    } else {
        x == slot_empty_fn()
    }
}

/// The state's invariants, in runs without pointers created from integers.
pub open spec fn sinv(s: WatchedState) -> bool {
    &&& s.tree_count == 0
    &&& !s.exposed_values
    &&& slot_inv(s.w, 1u8) && slot_inv(s.t, 2u8)
    &&& !s.e1.chosen ==> !s.e1.exposed
    &&& !s.e2.chosen ==> !s.e2.exposed
    &&& s.w.anc & 2u8 != 0u8 ==> s.t.chosen
    &&& s.t.anc & 1u8 != 0u8 ==> s.w.chosen
    &&& !(s.w.anc & 2u8 != 0u8 && s.t.anc & 1u8 != 0u8)
    &&& s.w.chosen && s.w.anc & 2u8 != 0u8 && s.w.protected ==> anc_ok(slot_node(s.w), slot_node(
        s.t))
    &&& s.t.chosen && s.t.anc & 1u8 != 0u8 && s.t.protected ==> anc_ok(slot_node(s.t), slot_node(
        s.w))
}

/// A tag's invariants: its `W` and `T` bits name filled slots and are closed under ancestors;
/// a slot's own reference, and a `Cell` tag reborrowed from it, belong to a filled slot, and for
/// `W` and `T` have the slot's ancestors as their `below`.
pub open spec fn tag_inv(s: WatchedState, tag: u8) -> bool {
    &&& tag <= 0xE0u8
    &&& tag & 1u8 != 0u8 ==> s.w.chosen
    &&& tag & 2u8 != 0u8 ==> s.t.chosen
    &&& tag & 1u8 != 0u8 && s.w.anc & 2u8 != 0u8 ==> tag & 2u8 != 0u8
    &&& tag & 2u8 != 0u8 && s.t.anc & 1u8 != 0u8 ==> tag & 1u8 != 0u8
    &&& tag & 15u8 != 0u8 && (tag >> 4u8 == 1u8 || tag >> 4u8 == 5u8) ==> s.w.anc == tag & 15u8
    &&& tag & 15u8 != 0u8 && (tag >> 4u8 == 2u8 || tag >> 4u8 == 6u8) ==> s.t.anc == tag & 15u8
    &&& tag & 15u8 != 0u8 && (tag >> 4u8 == 3u8 || tag >> 4u8 == 7u8) ==> s.e1.chosen
    &&& tag & 15u8 != 0u8 && (tag >> 4u8 == 4u8 || tag >> 4u8 == 8u8) ==> s.e2.chosen
}

/// The own reference of `W`, of `T`.
pub open spec fn is_wtag(tag: u8) -> bool {
    tag & 15u8 != 0u8 && tag >> 4u8 == 1u8
}

pub open spec fn is_ttag(tag: u8) -> bool {
    tag & 15u8 != 0u8 && tag >> 4u8 == 2u8
}

/// The code's run and the two watched monitors' runs (`WDrv`) agree.
#[verifier::opaque]
pub open spec fn irel(d: IDrv, d1: WDrv, d2: WDrv) -> bool {
    &&& sinv(d.s)
    &&& d1.m == view_wt(d.s)
    &&& d2.m == view_tw(d.s)
    &&& d1.bits.len() == d.tags.len() && d2.bits.len() == d.tags.len()
    &&& d.fw.len() == d.tags.len() && d.ft.len() == d.tags.len()
    &&& forall|e: int|
        #![trigger d.tags[e]]
        0 <= e < d.tags.len() ==> {
            &&& tag_inv(d.s, d.tags[e])
            &&& d1.bits[e] == bits_of(d.tags[e], 1u8, 2u8)
            &&& d2.bits[e] == bits_of(d.tags[e], 2u8, 1u8)
            &&& is_wtag(d.tags[e]) == (d1.wtag == Some(e as nat))
            &&& is_ttag(d.tags[e]) == (d1.ttag == Some(e as nat))
        }
    &&& d2.wtag == d1.ttag && d2.ttag == d1.wtag
    &&& (d1.wtag is Some) == d.s.w.chosen
    &&& (d1.ttag is Some) == d.s.t.chosen
    &&& d1.wtag is Some ==> d1.wtag->Some_0 < d.tags.len()
    &&& d1.ttag is Some ==> d1.ttag->Some_0 < d.tags.len()
}

/// After a read through `tag` that both views accept, the slots above `tag` are initialized
/// and not Disabled (the retag then creates the new tag below them).
pub open spec fn read_mark(s: WatchedState, tag: u8) -> bool {
    &&& tag & 1u8 != 0u8 && s.w.chosen ==> s.w.initialized && s.w.valid
    &&& tag & 2u8 != 0u8 && s.t.chosen ==> s.t.initialized && s.t.valid
}

/// The verdict of a code for the watched monitor's result.
pub open spec fn same_out(c: u8, o: WOut) -> bool {
    &&& (c == WATCHED_OK) == (o is Ok)
    &&& o is Ub ==> code_ub(c)
    &&& o is Unsup ==> code_unsup(c)
}

/// The slots of a state after `watched_apply` with these kinds for `W` and `T`, as the views
/// see them.
#[verifier::spinoff_prover]
pub proof fn lemma_views_step(s: WatchedState, s2: WatchedState, lw: bool, fw: bool, lt: bool,
    ft: bool, wr: bool, m1: WMon, m2: WMon)
    requires
        sinv(s),
        !(lw && fw),
        !(lt && ft),
        s.w.chosen || (!lw && !fw),
        s.t.chosen || (!lt && !ft),
        check_fn(s.w, lw, fw, wr) == WATCHED_OK,
        check_fn(s.t, lt, ft, wr) == WATCHED_OK,
        slot_node(s2.w) == slot_node(step_fn(s.w, lw, fw, wr)),
        slot_node(s2.t) == slot_node(step_fn(s.t, lt, ft, wr)),
        s2.w == (WatchedSlot { since_write: s2.w.since_write, ..step_fn(s.w, lw, fw, wr) }),
        s2.t == (WatchedSlot { since_write: s2.t.since_write, ..step_fn(s.t, lt, ft, wr) }),
        !s.w.chosen ==> s2.w == s.w,
        !s.t.chosen ==> s2.t == s.t,
        s2.e1.exposed == s.e1.exposed && s2.e2.exposed == s.e2.exposed,
        s2.e1.chosen == s.e1.chosen && s2.e2.chosen == s.e2.chosen,
        s2.tree_count == s.tree_count && s2.exposed_values == s.exposed_values
            && s2.root_exposed == s.root_exposed && s2.unknown_exposed == s.unknown_exposed
            && s2.many_exposed == s.many_exposed,
        // The kinds keep the order of the slots (`lemma_anc_ok_step`).
        s.w.anc & 2u8 != 0u8 && s.w.chosen ==> (lw ==> lt) && (ft ==> fw),
        s.t.anc & 1u8 != 0u8 && s.t.chosen ==> (lt ==> lw) && (fw ==> ft),
        m1 == (WMon {
            w: match wview(s.w) {
                Some(n) => Some(kstep(n, kind_of(lw, fw), wr)->Some_0),
                None => None,
            },
            t: t_after(tview(s.t), lt, wr),
            ..view_wt(s)
        }),
        m2 == (WMon {
            w: match wview(s.t) {
                Some(n) => Some(kstep(n, kind_of(lt, ft), wr)->Some_0),
                None => None,
            },
            t: t_after(tview(s.w), lw, wr),
            ..view_tw(s)
        }),
    ensures
        sinv(s2),
        view_wt(s2) == m1,
        view_tw(s2) == m2,
{
    if s.w.chosen {
        lemma_slot_step(s.w, lw, fw, wr);
        lemma_slot_keep(s.w, lw, fw, wr);
        if s.w.protected {
            lemma_slot_summ(s.w, lw, fw, wr);
        }
    }
    if s.t.chosen {
        lemma_slot_step(s.t, lt, ft, wr);
        lemma_slot_keep(s.t, lt, ft, wr);
        if s.t.protected {
            lemma_slot_summ(s.t, lt, ft, wr);
        }
    }
    if s.w.chosen && s.w.anc & 2u8 != 0u8 && s.w.protected {
        lemma_anc_ok_step(slot_node(s.w), slot_node(s.t), kind_of(lw, fw), kind_of(lt, ft), wr);
    }
    if s.t.chosen && s.t.anc & 1u8 != 0u8 && s.t.protected {
        lemma_anc_ok_step(slot_node(s.t), slot_node(s.w), kind_of(lt, ft), kind_of(lw, fw), wr);
    }
}

/// `watched_wrote` on one slot.
pub open spec fn wrote_slot(x: WatchedSlot, wrote: bool) -> WatchedSlot {
    WatchedSlot { since_write: x.since_write && !wrote, ..x }
}

/// `watched_access` for a known tag, without wildcard trees: `W` and `T` take the access as
/// local if the tag is below them and foreign otherwise.
#[verifier::spinoff_prover]
pub proof fn lemma_access_known(s: WatchedState, tag: u8, wr: bool)
    requires
        s.tree_count == 0,
        !s.exposed_values,
        tag <= 0xE0u8,
    ensures
        ({
            let lw = s.w.chosen && tag & 1u8 != 0u8;
            let fw = s.w.chosen && tag & 1u8 == 0u8;
            let lt = s.t.chosen && tag & 2u8 != 0u8;
            let ft = s.t.chosen && tag & 2u8 == 0u8;
            let r = access_fn(s, tag, wr);
            let ok = r.0 == WATCHED_OK;
            &&& r.0 == check_fn(s.w, lw, fw, wr)
            &&& r.1.w == wrote_slot(step_fn(s.w, lw && ok, fw && ok, wr), ok && wr)
            &&& r.1.t == wrote_slot(step_fn(s.t, lt && ok, ft && ok, wr), ok && wr)
            &&& r.1.e1.exposed == s.e1.exposed && r.1.e2.exposed == s.e2.exposed
            &&& r.1.e1.chosen == s.e1.chosen && r.1.e2.chosen == s.e2.chosen
            &&& r.1.tree_count == s.tree_count && r.1.exposed_values == s.exposed_values
                && r.1.root_exposed == s.root_exposed && r.1.unknown_exposed == s.unknown_exposed
                && r.1.many_exposed == s.many_exposed
        }),
{
    hide(wild_fn);
    let below = tag & 15u8;
    let c = chosen_fn(s);
    lemma_mask_bits(s.w.chosen, s.t.chosen, s.e1.chosen, s.e2.chosen);
    lemma_acc_bits(tag, c);
}

/// `watched_access` for the unknown tag: unsupported.
pub proof fn lemma_access_unknown(s: WatchedState, wr: bool)
    requires
        sinv(s),
    ensures
        access_fn(s, WATCHED_UNKNOWN_TAG, wr).0 == WATCHED_UNKNOWN,
{
    hide(wild_fn);
}

/// The watched monitor's access through a pointer of the allocation's own tree.
pub proof fn lemma_wm_access_bits(m: WMon, b: WBits, wr: bool)
    requires
        !b.wild,
        m.w is Some ==> !m.w->Some_0.cell,
    ensures
        wm_access(m, WPtr::Bits(b), wr) == (match m.w {
            None => WOut::Ok(WMon { t: t_after(m.t, b.t, wr), ..m }),
            Some(n) => match kstep(n, if b.w { K::L } else { K::F }, wr) {
                Some(n2) => WOut::Ok(WMon { w: Some(n2), t: t_after(m.t, b.t, wr), ..m }),
                None => WOut::Ub,
            },
        }),
{
}

/// `W` and `T` are filled with the same ancestors in both states (the tags' invariants carry
/// over).
pub open spec fn same_wt(s: WatchedState, s2: WatchedState) -> bool {
    &&& s2.w.chosen == s.w.chosen && s2.w.anc == s.w.anc
    &&& s2.t.chosen == s.t.chosen && s2.t.anc == s.t.anc
    &&& s2.e1.chosen == s.e1.chosen && s2.e2.chosen == s.e2.chosen
}

pub proof fn lemma_same_wt(s: WatchedState, s2: WatchedState, tag: u8)
    requires
        same_wt(s, s2),
        tag_inv(s, tag),
    ensures
        tag_inv(s2, tag),
{
}

/// An access through a known tag, on the state: the code's verdict is the first view's, and
/// both views step as the watched monitor does.
#[verifier::spinoff_prover]
pub proof fn lemma_c_access_known(s: WatchedState, tag: u8, wr: bool)
    requires
        sinv(s),
        tag_inv(s, tag),
    ensures
        ({
            let r = access_fn(s, tag, wr);
            let o1 = wm_access(view_wt(s), WPtr::Bits(bits_of(tag, 1u8, 2u8)), wr);
            let o2 = wm_access(view_tw(s), WPtr::Bits(bits_of(tag, 2u8, 1u8)), wr);
            &&& same_out(r.0, o1)
            &&& !(o1 is Unsup)
            &&& !(o2 is Unsup)
            &&& o1 is Ok ==> (r.1.w.protected && r.1.w.strong && r.1.w.initialized) == (
                o1->Ok_0.w is Some && strong_init(o1->Ok_0.w->Some_0))
            &&& o1 is Ok && o2 is Ok ==> {
                &&& sinv(r.1)
                &&& view_wt(r.1) == o1->Ok_0
                &&& view_tw(r.1) == o2->Ok_0
                &&& same_wt(s, r.1)
                &&& !wr ==> read_mark(r.1, tag)
            }
        }),
{
    hide(access_fn);
    let b1 = bits_of(tag, 1u8, 2u8);
    let b2 = bits_of(tag, 2u8, 1u8);
    let lw = s.w.chosen && tag & 1u8 != 0u8;
    let fw = s.w.chosen && tag & 1u8 == 0u8;
    let lt = s.t.chosen && tag & 2u8 != 0u8;
    let ft = s.t.chosen && tag & 2u8 == 0u8;
    lemma_access_known(s, tag, wr);
    let r = access_fn(s, tag, wr);
    assert(!s.w.chosen ==> r.1.w == s.w);
    assert(!s.t.chosen ==> r.1.t == s.t);
    lemma_wm_access_bits(view_wt(s), b1, wr);
    lemma_wm_access_bits(view_tw(s), b2, wr);
    if s.w.chosen {
        lemma_slot_check(s.w, lw, fw, wr);
    } else {
        lemma_slot_none(s.w, wr);
    }
    if s.t.chosen {
        lemma_slot_check(s.t, lt, ft, wr);
    } else {
        lemma_slot_none(s.t, wr);
    }
    let o1 = wm_access(view_wt(s), WPtr::Bits(b1), wr);
    let o2 = wm_access(view_tw(s), WPtr::Bits(b2), wr);
    assert(same_out(r.0, o1));
    if o1 is Ok && s.w.chosen {
        lemma_slot_step(s.w, lw, fw, wr);
        lemma_slot_keep(s.w, lw, fw, wr);
        assert(o1->Ok_0.w == Some(slot_node(r.1.w)));
    }
    if o1 is Ok && o2 is Ok {
        assert(r.0 == WATCHED_OK);
        assert(check_fn(s.t, lt, ft, wr) == WATCHED_OK);
        lemma_views_step(s, r.1, lw, fw, lt, ft, wr, o1->Ok_0, o2->Ok_0);
        if s.w.chosen {
            lemma_slot_keep(s.w, lw, fw, wr);
        }
        if s.t.chosen {
            lemma_slot_keep(s.t, lt, ft, wr);
        }
    }
}

/// An access: the code's verdict is the first view's, and both views step as the watched
/// monitor does.
pub proof fn lemma_c_access(d: IDrv, d1: WDrv, d2: WDrv, p: TPtr, wr: bool)
    requires
        irel(d, d1, d2),
        !(p is Int),
    ensures
        ({
            let r = access_fn(d.s, itag(d, p), wr);
            let o1 = wm_access(d1.m, wptr(d1, p), wr);
            let o2 = wm_access(d2.m, wptr(d2, p), wr);
            &&& same_out(r.0, o1)
            &&& (o2 is Unsup) == (o1 is Unsup)
            &&& o1 is Ok ==> (r.1.w.protected && r.1.w.strong && r.1.w.initialized) == (
                o1->Ok_0.w is Some && strong_init(o1->Ok_0.w->Some_0))
            &&& o1 is Ok && o2 is Ok ==> irel(IDrv { s: r.1, ..d }, WDrv { m: o1->Ok_0, ..d1 },
                WDrv { m: o2->Ok_0, ..d2 })
            &&& o1 is Ok && o2 is Ok && !wr ==> read_mark(r.1, itag(d, p))
        }),
{
    hide(access_fn);
    hide(wm_access);
    reveal(irel);
    let s = d.s;
    let tag = itag(d, p);
    if p is Tag && p->Tag_0 < d.tags.len() {
        let e = p->Tag_0 as int;
        assert(tag == d.tags[e]);
        assert(tag_inv(s, tag));
        assert(wptr(d1, p) == WPtr::Bits(bits_of(tag, 1u8, 2u8)));
        assert(wptr(d2, p) == WPtr::Bits(bits_of(tag, 2u8, 1u8)));
        lemma_c_access_known(s, tag, wr);
        let r = access_fn(s, tag, wr);
        let o1 = wm_access(d1.m, wptr(d1, p), wr);
        let o2 = wm_access(d2.m, wptr(d2, p), wr);
        if o1 is Ok && o2 is Ok {
            assert forall|i: int| #![trigger d.tags[i]] 0 <= i < d.tags.len() implies tag_inv(r.1,
                d.tags[i]) by {
                lemma_same_wt(s, r.1, d.tags[i]);
            }
            assert(irel(IDrv { s: r.1, ..d }, WDrv { m: o1->Ok_0, ..d1 }, WDrv { m: o2->Ok_0,
                ..d2 }));
        }
    } else {
        assert(tag == WATCHED_UNKNOWN_TAG);
        assert(wptr(d1, p) == WPtr::Unknown);
        assert(wptr(d2, p) == WPtr::Unknown);
        reveal(wm_access);
        lemma_access_unknown(s, wr);
    }
}

// ---------------------------------------------------------------------------------------------
// The new tag of a retag
// ---------------------------------------------------------------------------------------------

/// The tag `watched_new_borrow` returns (`nb_result_ok`).
pub open spec fn nb_tag(s0: WatchedState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, choice: u8) -> u8
{
    let p = nb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice);
    if p.other {
        WATCHED_OTHER_TAG
    } else if p.unknown || (p.is_cell && p.wild) || p.tree_full {
        WATCHED_UNKNOWN_TAG
    } else if p.is_cell {
        cell_tag_fn(parent)
    } else if p.pick_w {
        0x10u8 | p.anc
    } else if p.pick_t {
        0x20u8 | p.anc
    } else if p.pick_e1 {
        0x30u8 | p.anc
    } else if p.pick_e2 {
        0x40u8 | p.anc
    } else if p.below != 0 {
        p.below
    } else {
        (((p.tree % 14) + 1) as u8) << 4u8
    }
}

pub proof fn lemma_nb_tag(s0: WatchedState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, choice: u8, r: u8)
    ensures
        nb_result_ok(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            choice, r) == (r == nb_tag(s0, parent, in_object, covers, in_cell, freeze, is_shared,
            is_protected, choice)),
{
}

pub proof fn lemma_or_bits(a: u8, b: u8)
    ensures
        ((a | b) & 1u8 != 0u8) == (a & 1u8 != 0u8 || b & 1u8 != 0u8),
        ((a | b) & 2u8 != 0u8) == (a & 2u8 != 0u8 || b & 2u8 != 0u8),
        a < 16u8 && b < 16u8 ==> (a | b) < 16u8,
        a & 15u8 < 16u8,
{
    assert({
        &&& ((a | b) & 1u8 != 0u8) == (a & 1u8 != 0u8 || b & 1u8 != 0u8)
        &&& ((a | b) & 2u8 != 0u8) == (a & 2u8 != 0u8 || b & 2u8 != 0u8)
        &&& a < 16u8 && b < 16u8 ==> (a | b) < 16u8
        &&& a & 15u8 < 16u8
    }) by (bit_vector);
}

/// The own reference of a slot: `below` its ancestors, `hi` one more than the slot.
pub proof fn lemma_own_tags(anc: u8)
    requires
        anc < 16u8,
    ensures
        (0x10u8 | anc) & 15u8 == anc && (0x10u8 | anc) >> 4u8 == 1u8 && (0x10u8 | anc) <= 0xE0u8,
        (0x20u8 | anc) & 15u8 == anc && (0x20u8 | anc) >> 4u8 == 2u8 && (0x20u8 | anc) <= 0xE0u8,
        (0x30u8 | anc) & 15u8 == anc && (0x30u8 | anc) >> 4u8 == 3u8 && (0x30u8 | anc) <= 0xE0u8,
        (0x40u8 | anc) & 15u8 == anc && (0x40u8 | anc) >> 4u8 == 4u8 && (0x40u8 | anc) <= 0xE0u8,
        ((0x10u8 | anc) & 1u8 != 0u8) == (anc & 1u8 != 0u8) && ((0x10u8 | anc) & 2u8 != 0u8) == (
            anc & 2u8 != 0u8),
        ((0x20u8 | anc) & 1u8 != 0u8) == (anc & 1u8 != 0u8) && ((0x20u8 | anc) & 2u8 != 0u8) == (
            anc & 2u8 != 0u8),
        ((0x30u8 | anc) & 1u8 != 0u8) == (anc & 1u8 != 0u8) && ((0x30u8 | anc) & 2u8 != 0u8) == (
            anc & 2u8 != 0u8),
        ((0x40u8 | anc) & 1u8 != 0u8) == (anc & 1u8 != 0u8) && ((0x40u8 | anc) & 2u8 != 0u8) == (
            anc & 2u8 != 0u8),
{
    assert({
        &&& (0x10u8 | anc) & 15u8 == anc && (0x10u8 | anc) >> 4u8 == 1u8 && (0x10u8 | anc) <= 0xE0u8
        &&& (0x20u8 | anc) & 15u8 == anc && (0x20u8 | anc) >> 4u8 == 2u8 && (0x20u8 | anc) <= 0xE0u8
        &&& (0x30u8 | anc) & 15u8 == anc && (0x30u8 | anc) >> 4u8 == 3u8 && (0x30u8 | anc) <= 0xE0u8
        &&& (0x40u8 | anc) & 15u8 == anc && (0x40u8 | anc) >> 4u8 == 4u8 && (0x40u8 | anc) <= 0xE0u8
        &&& ((0x10u8 | anc) & 1u8 != 0u8) == (anc & 1u8 != 0u8)
        &&& ((0x10u8 | anc) & 2u8 != 0u8) == (anc & 2u8 != 0u8)
        &&& ((0x20u8 | anc) & 1u8 != 0u8) == (anc & 1u8 != 0u8)
        &&& ((0x20u8 | anc) & 2u8 != 0u8) == (anc & 2u8 != 0u8)
        &&& ((0x30u8 | anc) & 1u8 != 0u8) == (anc & 1u8 != 0u8)
        &&& ((0x30u8 | anc) & 2u8 != 0u8) == (anc & 2u8 != 0u8)
        &&& ((0x40u8 | anc) & 1u8 != 0u8) == (anc & 1u8 != 0u8)
        &&& ((0x40u8 | anc) & 2u8 != 0u8) == (anc & 2u8 != 0u8)
    }) by (bit_vector)
        requires
            anc < 16u8,
    ;
}

/// A `Cell` tag has its parent's `below`, and is no slot's own reference.
pub proof fn lemma_cell_tag(tag: u8)
    requires
        tag <= 0xE0u8,
    ensures
        cell_tag_fn(tag) & 15u8 == tag & 15u8,
        cell_tag_fn(tag) <= 0xE0u8,
        !is_wtag(cell_tag_fn(tag)),
        !is_ttag(cell_tag_fn(tag)),
        tag & 15u8 != 0u8 && tag >> 4u8 >= 1u8 && tag >> 4u8 <= 4u8 ==> cell_tag_fn(tag) >> 4u8
            == ((tag >> 4u8) + 4u8) as u8,
        !(tag & 15u8 != 0u8 && tag >> 4u8 >= 1u8 && tag >> 4u8 <= 4u8) ==> cell_tag_fn(tag) == tag,
{
    if tag & 15u8 != 0u8 && tag >> 4u8 >= 1u8 && tag >> 4u8 <= 4u8 {
        assert({
            &&& (tag + 0x40u8) as u8 & 15u8 == tag & 15u8
            &&& (tag + 0x40u8) as u8 <= 0xE0u8
            &&& (tag + 0x40u8) as u8 >> 4u8 >= 5u8
            &&& (tag + 0x40u8) as u8 >> 4u8 == ((tag >> 4u8) + 4u8) as u8
        }) by (bit_vector)
            requires
                tag & 15u8 != 0u8,
                tag >> 4u8 >= 1u8,
                tag >> 4u8 <= 4u8,
        ;
    }
}

/// The tag of a pointer of the allocation's own tree that is below no slot.
pub proof fn lemma_plain_tag()
    ensures
        (((0u8 % 14u8) + 1u8) as u8) << 4u8 == 0x10u8,
        0x10u8 & 15u8 == 0u8,
        0x10u8 & 1u8 == 0u8 && 0x10u8 & 2u8 == 0u8,
{
    assert((((0u8 % 14u8) + 1u8) as u8) << 4u8 == 0x10u8) by (bit_vector);
    assert(0x10u8 & 15u8 == 0u8 && 0x10u8 & 1u8 == 0u8 && 0x10u8 & 2u8 == 0u8) by (bit_vector);
}

/// `watched_new_borrow` from a known tag, without wildcard trees: what it fills and returns.
#[verifier::spinoff_prover]
pub proof fn lemma_nb_known(s0: WatchedState, tag: u8, g: Retag, ch: u8)
    requires
        sinv(s0),
        tag_inv(s0, tag),
    ensures
        ({
            let pl = nb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch);
            let r = nb_tag(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch);
            &&& !pl.grow && pl.tc == 0 && pl.tree == 0
            &&& pl.interior == g_interior(g)
            &&& pl.is_cell == new_is_cell(g)
            &&& pl.pick_w == (!new_is_cell(g) && ch == WATCHED_W && !s0.w.chosen)
            &&& pl.pick_t == (!new_is_cell(g) && ch == WATCHED_T && !s0.t.chosen && g.is_protected)
            &&& !(pl.pick_w && pl.pick_t)
            &&& pl.anc < 16u8
            &&& (pl.anc & 1u8 != 0u8) == (tag & 1u8 != 0u8 || pl.pick_w)
            &&& (pl.anc & 2u8 != 0u8) == (tag & 2u8 != 0u8 || pl.pick_t)
            &&& r <= 0xE0u8
            &&& (r & 1u8 != 0u8) == (tag & 1u8 != 0u8 || pl.pick_w)
            &&& (r & 2u8 != 0u8) == (tag & 2u8 != 0u8 || pl.pick_t)
            &&& is_wtag(r) == pl.pick_w
            &&& is_ttag(r) == pl.pick_t
            &&& pl.pick_w ==> r & 15u8 == pl.anc
            &&& pl.pick_t ==> r & 15u8 == pl.anc
            &&& pl.pick_e1 ==> r >> 4u8 == 3u8 && !pl.pick_w && !pl.pick_t
            &&& pl.pick_e2 ==> r >> 4u8 == 4u8 && !pl.pick_w && !pl.pick_t
            &&& pl.is_cell ==> r == cell_tag_fn(tag) && !pl.pick_w && !pl.pick_t && !pl.pick_e1
                && !pl.pick_e2
            &&& !pl.is_cell && !pl.pick_w && !pl.pick_t && !pl.pick_e1 && !pl.pick_e2 ==> (r & 15u8
                == 0u8 || r >> 4u8 == 0u8)
            &&& pl.pick_e1 ==> s0.e1.chosen == false
            &&& pl.pick_e2 ==> s0.e2.chosen == false
        }),
{
    let pl = nb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch);
    let r = nb_tag(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, ch);
    let below = tag & 15u8;
    let m = mask_fn(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2);
    lemma_mask_bits(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2);
    lemma_or_bits(below, m);
    lemma_or_bits(tag, 0u8);
    lemma_acc_bits(tag, 0u8);
    assert(pl.below == below);
    assert(pl.anc == below | m);
    assert(m < 16u8) by {
        assert(m & 15u8 == m);
        assert(m & 15u8 < 16u8) by (bit_vector);
    }
    lemma_own_tags(pl.anc);
    lemma_cell_tag(tag);
    lemma_plain_tag();
    if pl.pick_e1 || pl.pick_e2 {
        assert(!pl.pick_w && !pl.pick_t);
    }
    if !pl.is_cell && !pl.pick_w && !pl.pick_t && !pl.pick_e1 && !pl.pick_e2 && below != 0u8 {
        assert(r == below);
        assert(below & 15u8 == below) by (bit_vector)
            requires
                below == tag & 15u8,
        ;
        assert(below >> 4u8 == 0u8) by (bit_vector)
            requires
                below == tag & 15u8,
        ;
    }
    if !pl.is_cell && !pl.pick_w && !pl.pick_t && !pl.pick_e1 && !pl.pick_e2 && below == 0u8 {
        assert(r == 0x10u8);
    }
    if pl.pick_e1 {
        assert(r == 0x30u8 | pl.anc);
    }
    if pl.pick_e2 {
        assert(r == 0x40u8 | pl.anc);
    }
    lemma_acc_bits(r, 0u8);
    let anc = pl.anc;
    if pl.pick_w {
        assert(anc & 1u8 != 0u8);
        assert(anc != 0u8) by (bit_vector)
            requires
                anc & 1u8 != 0u8,
        ;
        assert(r == 0x10u8 | anc);
        assert(is_wtag(r));
    }
    if pl.pick_t {
        assert(anc & 2u8 != 0u8);
        assert(anc != 0u8) by (bit_vector)
            requires
                anc & 2u8 != 0u8,
        ;
        assert(r == 0x20u8 | anc);
        assert(is_ttag(r));
    }
    assert(!pl.grow && pl.tc == 0 && pl.tree == 0);
    assert(pl.interior == g_interior(g));
    assert(pl.is_cell == new_is_cell(g));
    assert(pl.pick_w == (!new_is_cell(g) && ch == WATCHED_W && !s0.w.chosen));
    assert(pl.pick_t == (!new_is_cell(g) && ch == WATCHED_T && !s0.t.chosen && g.is_protected));
    assert(pl.anc < 16u8);
    assert((pl.anc & 1u8 != 0u8) == (tag & 1u8 != 0u8 || pl.pick_w));
    assert((pl.anc & 2u8 != 0u8) == (tag & 2u8 != 0u8 || pl.pick_t));
    assert(r <= 0xE0u8);
    assert((r & 1u8 != 0u8) == (tag & 1u8 != 0u8 || pl.pick_w));
    assert((r & 2u8 != 0u8) == (tag & 2u8 != 0u8 || pl.pick_t));
    assert(is_wtag(r) == pl.pick_w);
    assert(is_ttag(r) == pl.pick_t);
}

/// `W` and `T` stay filled, with the same ancestors.
pub open spec fn grow_wt(s0: WatchedState, s: WatchedState) -> bool {
    &&& s0.w.chosen ==> s.w.chosen && s.w.anc == s0.w.anc
    &&& s0.t.chosen ==> s.t.chosen && s.t.anc == s0.t.anc
    &&& s0.e1.chosen ==> s.e1.chosen
    &&& s0.e2.chosen ==> s.e2.chosen
}

pub proof fn lemma_tag_grow(s0: WatchedState, s: WatchedState, tag: u8)
    requires
        sinv(s0),
        tag_inv(s0, tag),
        grow_wt(s0, s),
    ensures
        tag_inv(s, tag),
{
}

/// A retag from a known tag, on the state: the views of the new state are the watched
/// monitor's after `wm_pick`, and the new tag carries the bits `wm_pick` gives its pointer.
#[verifier::spinoff_prover]
pub proof fn lemma_c_new_known(s0: WatchedState, s: WatchedState, tag: u8, g: Retag, ch: u8)
    requires
        sinv(s0),
        tag_inv(s0, tag),
        nb_state(s0, s, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, ch),
        g.covers && !new_is_cell(g) ==> read_mark(s0, tag),
    ensures
        ({
            let pl = nb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch);
            let r = nb_tag(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch);
            let mb1 = wm_pick(view_wt(s0), bits_of(tag, 1u8, 2u8), g, pl.pick_w, pl.pick_t);
            let mb2 = wm_pick(view_tw(s0), bits_of(tag, 2u8, 1u8), g, pl.pick_t, pl.pick_w);
            &&& sinv(s)
            &&& view_wt(s) == mb1.0
            &&& view_tw(s) == mb2.0
            &&& mb1.1 == bits_of(r, 1u8, 2u8)
            &&& mb2.1 == bits_of(r, 2u8, 1u8)
            &&& tag_inv(s, r)
            &&& r != WATCHED_UNKNOWN_TAG
            &&& is_wtag(r) == pl.pick_w
            &&& is_ttag(r) == pl.pick_t
            &&& pl.pick_w == (s.w.chosen && !s0.w.chosen)
            &&& pl.pick_t == (s.t.chosen && !s0.t.chosen)
            &&& grow_wt(s0, s)
        }),
{
    reveal(nb_state);
    let pl = nb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch);
    let r = nb_tag(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, ch);
    lemma_nb_known(s0, tag, g, ch);
    let after = s0.any_write;
    if pl.pick_w {
        lemma_slot_fill(s0.w, g, pl.anc, 0u8, after);
    } else {
        lemma_slot_nofill(s0.w, pl.anc, pl.tree, g.covers, pl.interior, g.is_shared,
            g.is_protected, g.is_strong, after);
    }
    if pl.pick_t {
        lemma_slot_fill(s0.t, g, pl.anc, 0u8, after);
    } else {
        lemma_slot_nofill(s0.t, pl.anc, pl.tree, g.covers, pl.interior, g.is_shared,
            g.is_protected, g.is_strong, after);
    }
    if pl.pick_e1 {
        lemma_slot_fill(s0.e1, g, pl.anc, 0u8, after);
    } else {
        lemma_slot_nofill(s0.e1, pl.anc, pl.tree, g.covers, pl.interior, g.is_shared,
            g.is_protected, g.is_strong, after);
    }
    if pl.pick_e2 {
        lemma_slot_fill(s0.e2, g, pl.anc, 0u8, after);
    } else {
        lemma_slot_nofill(s0.e2, pl.anc, pl.tree, g.covers, pl.interior, g.is_shared,
            g.is_protected, g.is_strong, after);
    }
    let mb1 = wm_pick(view_wt(s0), bits_of(tag, 1u8, 2u8), g, pl.pick_w, pl.pick_t);
    let mb2 = wm_pick(view_tw(s0), bits_of(tag, 2u8, 1u8), g, pl.pick_t, pl.pick_w);
    assert(view_wt(s) == mb1.0);
    assert(view_tw(s) == mb2.0);
    assert(sinv(s));
    assert(grow_wt(s0, s));
    lemma_cell_tag(tag);
    lemma_tag_grow(s0, s, tag);
    assert(tag_inv(s, r));
}

/// A retag from the unknown tag creates no tag and changes no slot.
pub proof fn lemma_nb_unknown(s0: WatchedState, s: WatchedState, g: Retag, ch: u8)
    requires
        sinv(s0),
        nb_state(s0, s, WATCHED_UNKNOWN_TAG, true, g.covers, g.in_cell, g.freeze, g.is_shared,
            g.is_protected, g.is_strong, ch),
    ensures
        sinv(s),
        view_wt(s) == view_wt(s0),
        view_tw(s) == view_tw(s0),
        same_wt(s0, s),
        nb_tag(s0, WATCHED_UNKNOWN_TAG, true, g.covers, g.in_cell, g.freeze, g.is_shared,
            g.is_protected, ch) == WATCHED_UNKNOWN_TAG,
{
    reveal(nb_state);
    let pl = nb_plan(s0, WATCHED_UNKNOWN_TAG, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, ch);
    let after = s0.any_write;
    lemma_slot_nofill(s0.w, pl.anc, pl.tree, g.covers, pl.interior, g.is_shared, g.is_protected,
        g.is_strong, after);
    lemma_slot_nofill(s0.t, pl.anc, pl.tree, g.covers, pl.interior, g.is_shared, g.is_protected,
        g.is_strong, after);
    lemma_slot_nofill(s0.e1, pl.anc, pl.tree, g.covers, pl.interior, g.is_shared,
        g.is_protected, g.is_strong, after);
    lemma_slot_nofill(s0.e2, pl.anc, pl.tree, g.covers, pl.interior, g.is_shared,
        g.is_protected, g.is_strong, after);
}

/// The watched monitor's driver after the new tag of a retag (`drv_retag` after its read).
pub open spec fn drv_new(pw: bool, pt: bool, d: WDrv, p: TPtr, g: Retag) -> WDrv {
    let n = d.bits.len();
    let mn = wm_new(d.m, wptr(d, p), g, pw, pt);
    match mn.1 {
        WPtr::Bits(b) => WDrv {
            m: mn.0,
            bits: d.bits.push(b),
            wtag: if d.m.w is None && mn.0.w is Some {
                Some(n)
            } else {
                d.wtag
            },
            ttag: if d.m.t is NotYet && !(mn.0.t is NotYet) {
                Some(n)
            } else {
                d.ttag
            },
        },
        _ => WDrv { m: mn.0, ..d },
    }
}

/// `drv_retag` is its read, then `drv_new`.
pub proof fn lemma_drv_retag(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, d: WDrv,
    p: TPtr, g: Retag)
    ensures
        drv_retag(pw, pt, d, p, g) == (if g.covers && !new_is_cell(g) {
            match wm_access(d.m, wptr(d, p), false) {
                WOut::Ok(m1) => DOut::Ok(drv_new(pw(d.bits.len()), pt(d.bits.len()), WDrv {
                    m: m1,
                    ..d
                }, p, g)),
                WOut::Ub => DOut::Ub,
                WOut::Unsup => DOut::Unsup,
            }
        } else {
            DOut::Ok(drv_new(pw(d.bits.len()), pt(d.bits.len()), d, p, g))
        }),
{
    if g.covers && !new_is_cell(g) {
        let o = wm_access(d.m, wptr(d, p), false);
        if o is Ok {
            let m1 = o->Ok_0;
            assert((m1.w is None) == (d.m.w is None));
            assert((m1.t is NotYet) == (d.m.t is NotYet));
        }
    }
}

/// The code's run after the new tag of a retag (`watched_new_borrow`).
pub open spec fn inew(ch: u8, d: IDrv, p: TPtr, g: Retag, s: WatchedState) -> IDrv {
    let tag = itag(d, p);
    let pl = nb_plan(d.s, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch);
    let r = nb_tag(d.s, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, ch);
    if r == WATCHED_UNKNOWN_TAG {
        IDrv { s, ..d }
    } else {
        IDrv { s, tags: d.tags.push(r), fw: d.fw.push(pl.pick_w), ft: d.ft.push(pl.pick_t) }
    }
}

/// The new tag of a retag: both views pick as the watched monitor does, when the choices the
/// views make (`pw`, `pt`) are the slots the code fills.
pub proof fn lemma_c_new(d: IDrv, d1: WDrv, d2: WDrv, p: TPtr, g: Retag, ch: u8, s: WatchedState,
    pw: bool, pt: bool)
    requires
        irel(d, d1, d2),
        !(p is Int),
        nb_state(d.s, s, itag(d, p), true, g.covers, g.in_cell, g.freeze, g.is_shared,
            g.is_protected, g.is_strong, ch),
        g.covers && !new_is_cell(g) ==> read_mark(d.s, itag(d, p)),
        itag(d, p) != WATCHED_UNKNOWN_TAG ==> pw == nb_plan(d.s, itag(d, p), true, g.covers,
            g.in_cell, g.freeze, g.is_shared, g.is_protected, ch).pick_w && pt == nb_plan(d.s,
            itag(d, p), true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            ch).pick_t,
    ensures
        irel(inew(ch, d, p, g, s), drv_new(pw, pt, d1, p, g), drv_new(pt, pw, d2, p, g)),
{
    reveal(irel);
    let s0 = d.s;
    let tag = itag(d, p);
    let n = d.tags.len();
    if p is Tag && p->Tag_0 < d.tags.len() {
        let e = p->Tag_0 as int;
        assert(tag == d.tags[e]);
        assert(tag_inv(s0, tag));
        assert(wptr(d1, p) == WPtr::Bits(bits_of(tag, 1u8, 2u8)));
        assert(wptr(d2, p) == WPtr::Bits(bits_of(tag, 2u8, 1u8)));
        lemma_c_new_known(s0, s, tag, g, ch);
        let pl = nb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
            g.is_protected, ch);
        let r = nb_tag(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            ch);
        let di = inew(ch, d, p, g, s);
        let e1 = drv_new(pw, pt, d1, p, g);
        let e2 = drv_new(pt, pw, d2, p, g);
        assert(di.tags == d.tags.push(r));
        assert(e1.bits == d1.bits.push(bits_of(r, 1u8, 2u8)));
        assert(e2.bits == d2.bits.push(bits_of(r, 2u8, 1u8)));
        assert(e1.wtag == (if pl.pick_w { Some(n) } else { d1.wtag }));
        assert(e1.ttag == (if pl.pick_t { Some(n) } else { d1.ttag }));
        assert(e2.wtag == (if pl.pick_t { Some(n) } else { d2.wtag }));
        assert(e2.ttag == (if pl.pick_w { Some(n) } else { d2.ttag }));
        assert forall|i: int| #![trigger di.tags[i]] 0 <= i < di.tags.len() implies {
            &&& tag_inv(di.s, di.tags[i])
            &&& e1.bits[i] == bits_of(di.tags[i], 1u8, 2u8)
            &&& e2.bits[i] == bits_of(di.tags[i], 2u8, 1u8)
            &&& is_wtag(di.tags[i]) == (e1.wtag == Some(i as nat))
            &&& is_ttag(di.tags[i]) == (e1.ttag == Some(i as nat))
        } by {
            if i < n {
                assert(di.tags[i] == d.tags[i]);
                assert(e1.bits[i] == d1.bits[i]);
                assert(e2.bits[i] == d2.bits[i]);
                lemma_tag_grow(s0, s, d.tags[i]);
            } else {
                assert(i == n);
                assert(di.tags[i] == r);
                assert(e1.bits[i] == bits_of(r, 1u8, 2u8));
                assert(e2.bits[i] == bits_of(r, 2u8, 1u8));
            }
        }
        assert(irel(di, e1, e2));
    } else {
        assert(tag == WATCHED_UNKNOWN_TAG);
        assert(wptr(d1, p) == WPtr::Unknown);
        assert(wptr(d2, p) == WPtr::Unknown);
        lemma_nb_unknown(s0, s, g, ch);
        assert forall|i: int| #![trigger d.tags[i]] 0 <= i < d.tags.len() implies tag_inv(s,
            d.tags[i]) by {
            lemma_same_wt(s0, s, d.tags[i]);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The end of a protector
// ---------------------------------------------------------------------------------------------

/// The skipped-end bookkeeping changes only `maybe_disabled`.
pub open spec fn md_only(x: WatchedSlot, y: WatchedSlot) -> bool {
    y == (WatchedSlot { maybe_disabled: y.maybe_disabled, ..x })
}

pub proof fn lemma_end_skip(s: WatchedState, tag: u8)
    requires
        sinv(s),
        tag <= 0xE0u8,
    ensures
        ({
            let s1 = end_skip_state(s, tag);
            &&& md_only(s.w, s1.w) && md_only(s.t, s1.t) && md_only(s.e1, s1.e1) && md_only(s.e2,
                s1.e2)
            &&& s1 == (WatchedState { w: s1.w, t: s1.t, e1: s1.e1, e2: s1.e2, ..s })
            &&& sinv(s1)
            &&& view_wt(s1) == view_wt(s)
            &&& view_tw(s1) == view_tw(s)
            &&& same_wt(s, s1)
        }),
{
}

/// The masks of a protector end access.
pub proof fn lemma_end_bits(c: u8, a: u8, h: u8, bit: u8)
    ensures
        ((c & !a & !(h & !bit) & !0u8) & 1u8 != 0u8) == (c & 1u8 != 0u8 && a & 1u8 == 0u8 && !(h
            & 1u8 != 0u8 && bit & 1u8 == 0u8)),
        ((c & !a & !(h & !bit) & !0u8) & 2u8 != 0u8) == (c & 2u8 != 0u8 && a & 2u8 == 0u8 && !(h
            & 2u8 != 0u8 && bit & 2u8 == 0u8)),
{
    assert({
        &&& ((c & !a & !(h & !bit) & !0u8) & 1u8 != 0u8) == (c & 1u8 != 0u8 && a & 1u8 == 0u8 && !(
            h & 1u8 != 0u8 && bit & 1u8 == 0u8))
        &&& ((c & !a & !(h & !bit) & !0u8) & 2u8 != 0u8) == (c & 2u8 != 0u8 && a & 2u8 == 0u8 && !(
            h & 2u8 != 0u8 && bit & 2u8 == 0u8))
    }) by (bit_vector);
}

/// The kinds of a protector end access for `W` and `T`, without wildcard trees.
pub open spec fn end_go_w(s1: WatchedState, tag: u8) -> bool {
    is_wtag(tag) && s1.w.protected && s1.w.initialized && s1.w.valid
}

pub open spec fn end_go_t(s1: WatchedState, tag: u8) -> bool {
    is_ttag(tag) && s1.t.protected && s1.t.initialized && s1.t.valid
}

pub open spec fn end_wr(s1: WatchedState, tag: u8) -> bool {
    (end_go_w(s1, tag) && s1.w.active && !s1.w.frozen) || (end_go_t(s1, tag) && s1.t.active
        && !s1.t.frozen)
}

pub open spec fn end_lw(s1: WatchedState, tag: u8) -> bool {
    (end_go_w(s1, tag) && s1.w.chosen) || (end_go_t(s1, tag) && s1.w.chosen && s1.t.anc & 1u8
        != 0u8)
}

pub open spec fn end_fw(s1: WatchedState, tag: u8) -> bool {
    end_go_t(s1, tag) && s1.w.chosen && s1.t.anc & 1u8 == 0u8 && s1.w.anc & 2u8 == 0u8
}

pub open spec fn end_lt(s1: WatchedState, tag: u8) -> bool {
    (end_go_t(s1, tag) && s1.t.chosen) || (end_go_w(s1, tag) && s1.t.chosen && s1.w.anc & 2u8
        != 0u8)
}

pub open spec fn end_ft(s1: WatchedState, tag: u8) -> bool {
    end_go_w(s1, tag) && s1.t.chosen && s1.w.anc & 2u8 == 0u8 && s1.t.anc & 1u8 == 0u8
}

/// `end_plan` without wildcard trees.
#[verifier::spinoff_prover]
pub proof fn lemma_end_plan(s1: WatchedState, tag: u8)
    requires
        sinv(s1),
        tag <= 0xE0u8,
    ensures
        ({
            let pl = end_plan(s1, tag);
            &&& pl.is_w == is_wtag(tag)
            &&& pl.is_t == is_ttag(tag)
            &&& !pl.in_wild_tree && !pl.many
            &&& (pl.go && pl.is_write) == end_wr(s1, tag)
            &&& (s1.w.chosen && pl.local & 1u8 != 0u8) == end_lw(s1, tag)
            &&& (s1.w.chosen && pl.foreign & 1u8 != 0u8) == end_fw(s1, tag)
            &&& (s1.t.chosen && pl.local & 2u8 != 0u8) == end_lt(s1, tag)
            &&& (s1.t.chosen && pl.foreign & 2u8 != 0u8) == end_ft(s1, tag)
        }),
{
    let pl = end_plan(s1, tag);
    assert(end_below(tag) == tag & 15u8);
    assert(end_hi(tag) == tag >> 4u8);
    assert(pl.is_w == is_wtag(tag));
    assert(pl.is_t == is_ttag(tag));
    assert(pl.wild_slots == 0u8);
    let bit = pl.bit;
    assert(bit & 0u8 == 0u8) by (bit_vector);
    assert(!pl.in_wild_tree && !pl.many && pl.skip == 0u8);
    lemma_mask_bits(pl.is_w, pl.is_t, false, false);
    let h = holders_fn(s1, pl.bit);
    lemma_mask_bits(s1.w.chosen && s1.w.anc & pl.bit != 0u8, s1.t.chosen && s1.t.anc & pl.bit
        != 0u8, s1.e1.chosen && s1.e1.anc & pl.bit != 0u8, s1.e2.chosen && s1.e2.anc & pl.bit
        != 0u8);
    lemma_mask_bits(s1.w.chosen, s1.t.chosen, s1.e1.chosen, s1.e2.chosen);
    lemma_end_bits(pl.chosen, pl.anc, h, pl.bit);
    assert(!(pl.is_w && pl.is_t));
    assert((1u8 | 0u8 | 0u8 | 0u8) == 1u8 && (0u8 | 2u8 | 0u8 | 0u8) == 2u8 && (0u8 | 0u8 | 0u8
        | 0u8) == 0u8) by (bit_vector);
    assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8) by (bit_vector);
    if pl.is_w {
        assert(pl.bit == 1u8);
    }
    if pl.is_t {
        assert(pl.bit == 2u8);
    }
}

/// `watched_end_protector` for a known tag, without wildcard trees: the access it applies
/// to `W` and `T`, after the skipped-end bookkeeping (`s1`).
#[verifier::spinoff_prover]
pub proof fn lemma_end_shape(s: WatchedState, tag: u8)
    requires
        sinv(s),
        tag <= 0xE0u8,
    ensures
        ({
            let s1 = end_skip_state(s, tag);
            let wr = end_wr(s1, tag);
            let lw = end_lw(s1, tag);
            let fw = end_fw(s1, tag);
            let lt = end_lt(s1, tag);
            let ft = end_ft(s1, tag);
            let r = end_fn(s, tag);
            let ok = r.0 == WATCHED_OK;
            &&& r.0 == check_fn(s1.w, lw, fw, wr)
            &&& r.1.w == unprotect_fn(step_fn(s1.w, lw && ok, fw && ok, wr), is_wtag(tag))
            &&& r.1.t == unprotect_fn(step_fn(s1.t, lt && ok, ft && ok, wr), is_ttag(tag))
            &&& r.1.e1.exposed == s.e1.exposed && r.1.e2.exposed == s.e2.exposed
            &&& r.1.e1.chosen == s.e1.chosen && r.1.e2.chosen == s.e2.chosen
            &&& r.1.tree_count == s.tree_count && r.1.exposed_values == s.exposed_values
                && r.1.root_exposed == s.root_exposed && r.1.unknown_exposed == s.unknown_exposed
                && r.1.many_exposed == s.many_exposed
        }),
{
    hide(skip_end_fn);
    lemma_end_skip(s, tag);
    let s1 = end_skip_state(s, tag);
    lemma_end_plan(s1, tag);
    lemma_end_shape_core(s, s1, tag);
}

/// `lemma_end_shape` from the plan's facts, with the slot functions folded.
#[verifier::spinoff_prover]
pub proof fn lemma_end_shape_core(s: WatchedState, s1: WatchedState, tag: u8)
    requires
        s1 == end_skip_state(s, tag),
        s1 == (WatchedState { w: s1.w, t: s1.t, e1: s1.e1, e2: s1.e2, ..s }),
        md_only(s.e1, s1.e1) && md_only(s.e2, s1.e2),
        ({
            let pl = end_plan(s1, tag);
            &&& pl.is_w == is_wtag(tag)
            &&& pl.is_t == is_ttag(tag)
            &&& !pl.in_wild_tree && !pl.many
            &&& (pl.go && pl.is_write) == end_wr(s1, tag)
            &&& (s1.w.chosen && pl.local & 1u8 != 0u8) == end_lw(s1, tag)
            &&& (s1.w.chosen && pl.foreign & 1u8 != 0u8) == end_fw(s1, tag)
            &&& (s1.t.chosen && pl.local & 2u8 != 0u8) == end_lt(s1, tag)
            &&& (s1.t.chosen && pl.foreign & 2u8 != 0u8) == end_ft(s1, tag)
        }),
    ensures
        ({
            let wr = end_wr(s1, tag);
            let lw = end_lw(s1, tag);
            let fw = end_fw(s1, tag);
            let lt = end_lt(s1, tag);
            let ft = end_ft(s1, tag);
            let r = end_fn(s, tag);
            let ok = r.0 == WATCHED_OK;
            &&& r.0 == check_fn(s1.w, lw, fw, wr)
            &&& r.1.w == unprotect_fn(step_fn(s1.w, lw && ok, fw && ok, wr), is_wtag(tag))
            &&& r.1.t == unprotect_fn(step_fn(s1.t, lt && ok, ft && ok, wr), is_ttag(tag))
            &&& r.1.e1.exposed == s.e1.exposed && r.1.e2.exposed == s.e2.exposed
            &&& r.1.e1.chosen == s.e1.chosen && r.1.e2.chosen == s.e2.chosen
            &&& r.1.tree_count == s.tree_count && r.1.exposed_values == s.exposed_values
                && r.1.root_exposed == s.root_exposed && r.1.unknown_exposed == s.unknown_exposed
                && r.1.many_exposed == s.many_exposed
        }),
{
    hide(end_plan);
    hide(end_skip_state);
    hide(check_fn);
    hide(end_wr);
    hide(end_lw);
    hide(end_fw);
    hide(end_lt);
    hide(end_ft);
}

/// The fields `watched_slot_unprotect` does not change.
pub proof fn lemma_unprotect_keep(x: WatchedSlot, e: bool)
    ensures ({
        let y = unprotect_fn(x, e);
        &&& y.chosen == x.chosen && y.anc == x.anc && y.tree == x.tree && y.exposed == x.exposed
        &&& y.protected == (x.protected && !e)
        &&& !e ==> y == x
    }),
{
}

pub proof fn lemma_anc_ok_unprotect(p: WNode, x: WNode)
    requires
        anc_ok(p, x),
    ensures
        anc_ok(p, w_unprotect(x)),
{
}

/// The end of `T`'s protector: the first view applies `T`'s protector end access to `w`, the
/// second unprotects its `w` (`T`, which the access does not change).
#[verifier::spinoff_prover]
pub proof fn lemma_c_end_t(s: WatchedState, tag: u8)
    requires
        sinv(s),
        tag_inv(s, tag),
        is_ttag(tag),
    ensures
        ({
            let r = end_fn(s, tag);
            let o1 = wm_end(view_wt(s), bits_of(tag, 1u8, 2u8), false, true);
            let o2 = wm_end(view_tw(s), bits_of(tag, 2u8, 1u8), true, false);
            &&& same_out(r.0, o1)
            &&& !(o1 is Unsup)
            &&& o2 is Ok
            &&& o1 is Ok ==> {
                &&& sinv(r.1)
                &&& view_wt(r.1) == o1->Ok_0
                &&& view_tw(r.1) == o2->Ok_0
                &&& same_wt(s, r.1)
            }
        }),
{
    hide(end_fn);
    hide(end_skip_state);
    hide(check_fn);
    hide(step_fn);
    hide(unprotect_fn);
    lemma_end_skip(s, tag);
    lemma_end_shape(s, tag);
    let s1 = end_skip_state(s, tag);
    let r = end_fn(s, tag);
    let wr = end_wr(s1, tag);
    let lw = end_lw(s1, tag);
    let fw = end_fw(s1, tag);
    let lt = end_lt(s1, tag);
    let ft = end_ft(s1, tag);
    let x = s1.w;
    let y = s1.t;
    lemma_same_wt(s, s1, tag);
    lemma_acc_bits(tag, 0u8);
    assert(!is_wtag(tag));
    assert(y.anc == tag & 15u8);
    assert(y.chosen);
    let go = end_go_t(s1, tag);
    assert(go == (y.protected && y.initialized && y.valid));
    assert(go == (y.protected && y.initialized)) by {
        if y.protected && y.initialized {
            assert(slot_node(y).protected && slot_node(y).initialized);
        }
    }
    assert(wr == (go && slot_perm(y) == Perm::Active));
    assert(!ft);
    assert(lt == go);
    let m1 = view_wt(s1);
    let m2 = view_tw(s1);
    let b1 = bits_of(tag, 1u8, 2u8);
    assert(b1.w == (y.anc & 1u8 != 0u8));
    // `T`'s own step: none.
    if go {
        lemma_end_self_noop(slot_node(y));
        assert(kstep(slot_node(y), K::L, wr) == Some(slot_node(y)));
        lemma_slot_check(y, true, false, wr);
        lemma_slot_step(y, true, false, wr);
    } else {
        lemma_slot_none(y, wr);
    }
    // `W`'s step.
    if x.chosen {
        lemma_slot_check(x, lw, fw, wr);
        if x.anc & 2u8 != 0u8 {
            assert(!lw && !fw);
        }
    } else {
        lemma_slot_none(x, wr);
    }
    if go && x.chosen && x.anc & 2u8 == 0u8 {
        assert(m1.t == TSlot::Open(slot_summ(y), true));
        assert((slot_summ(y) is Written) == wr);
        assert(w_step(slot_node(x), b1.w, wr) == kstep(slot_node(x), kind_of(lw, fw), wr));
    }
    let o1 = wm_end(m1, b1, false, true);
    let o2 = wm_end(m2, bits_of(tag, 2u8, 1u8), true, false);
    assert(same_out(r.0, o1));
    if o1 is Ok {
        let ok = r.0 == WATCHED_OK;
        assert(ok);
        let y1 = step_fn(y, lt, ft, wr);
        assert(slot_node(y1) == slot_node(y));
        assert(slot_ok(y1));
        lemma_slot_keep(y, lt, ft, wr);
        lemma_slot_unprotect(y1);
        lemma_unprotect_keep(y1, true);
        let x1 = step_fn(x, lw, fw, wr);
        lemma_unprotect_keep(x1, false);
        if x.chosen {
            lemma_slot_keep(x, lw, fw, wr);
            lemma_slot_step(x, lw, fw, wr);
            if x.protected {
                if lw {
                    lemma_end_local_noop(slot_node(y), slot_node(x));
                    assert(slot_node(x1) == slot_node(x));
                } else if fw {
                    lemma_slot_summ(x, lw, fw, wr);
                }
                assert(slot_summ(x1) == slot_summ(x));
            }
            if x.anc & 2u8 != 0u8 && x.protected {
                assert(kstep(slot_node(y), kind_of(lt, ft), wr) == Some(slot_node(y1)));
                lemma_anc_ok_step(slot_node(x), slot_node(y), K::N, kind_of(lt, ft), wr);
                lemma_anc_ok_unprotect(slot_node(x), slot_node(y1));
            }
        }
        assert(r.1.w == x1);
        assert(r.1.t == unprotect_fn(y1, true));
        assert(view_wt(r.1) == o1->Ok_0);
        assert(view_tw(r.1) == o2->Ok_0);
        assert(sinv(r.1));
    }
}

/// The end of `W`'s protector: the first view unprotects `w` (the access does not change it),
/// the second applies the protector end access of its `t` (`W`) to its `w` (`T`).
#[verifier::spinoff_prover]
pub proof fn lemma_c_end_w(s: WatchedState, tag: u8)
    requires
        sinv(s),
        tag_inv(s, tag),
        is_wtag(tag),
    ensures
        ({
            let r = end_fn(s, tag);
            let o1 = wm_end(view_wt(s), bits_of(tag, 1u8, 2u8), true, false);
            let o2 = wm_end(view_tw(s), bits_of(tag, 2u8, 1u8), false, true);
            &&& r.0 == WATCHED_OK
            &&& o1 is Ok
            &&& !(o2 is Unsup)
            &&& o2 is Ok ==> {
                &&& sinv(r.1)
                &&& view_wt(r.1) == o1->Ok_0
                &&& view_tw(r.1) == o2->Ok_0
                &&& same_wt(s, r.1)
            }
        }),
{
    hide(end_fn);
    hide(end_skip_state);
    hide(check_fn);
    hide(step_fn);
    hide(unprotect_fn);
    lemma_end_skip(s, tag);
    lemma_end_shape(s, tag);
    let s1 = end_skip_state(s, tag);
    let r = end_fn(s, tag);
    let wr = end_wr(s1, tag);
    let lw = end_lw(s1, tag);
    let fw = end_fw(s1, tag);
    let lt = end_lt(s1, tag);
    let ft = end_ft(s1, tag);
    let x = s1.w;
    let y = s1.t;
    lemma_same_wt(s, s1, tag);
    lemma_acc_bits(tag, 0u8);
    assert(!is_ttag(tag));
    assert(x.anc == tag & 15u8);
    assert(x.chosen);
    let go = end_go_w(s1, tag);
    assert(go == (x.protected && x.initialized && x.valid));
    assert(go == (x.protected && x.initialized)) by {
        if x.protected && x.initialized {
            assert(slot_node(x).protected && slot_node(x).initialized);
        }
    }
    assert(wr == (go && slot_perm(x) == Perm::Active));
    assert(!fw);
    assert(lw == go);
    let m1 = view_wt(s1);
    let m2 = view_tw(s1);
    let b2 = bits_of(tag, 2u8, 1u8);
    assert(b2.w == (x.anc & 2u8 != 0u8));
    // `W`'s own step: none.
    if go {
        lemma_end_self_noop(slot_node(x));
        assert(kstep(slot_node(x), K::L, wr) == Some(slot_node(x)));
        lemma_slot_check(x, true, false, wr);
        lemma_slot_step(x, true, false, wr);
    } else {
        lemma_slot_none(x, wr);
    }
    // `T`'s step.
    if y.chosen {
        lemma_slot_check(y, lt, ft, wr);
        if y.anc & 1u8 != 0u8 {
            assert(!lt && !ft);
        }
    } else {
        lemma_slot_none(y, wr);
    }
    if go && y.chosen && y.anc & 1u8 == 0u8 {
        assert(m2.t == TSlot::Open(slot_summ(x), true));
        assert((slot_summ(x) is Written) == wr);
        assert(w_step(slot_node(y), b2.w, wr) == kstep(slot_node(y), kind_of(lt, ft), wr));
    }
    let o1 = wm_end(m1, bits_of(tag, 1u8, 2u8), true, false);
    let o2 = wm_end(m2, b2, false, true);
    assert(r.0 == WATCHED_OK);
    if o2 is Ok {
        let x1 = step_fn(x, lw, fw, wr);
        assert(slot_node(x1) == slot_node(x));
        assert(slot_ok(x1));
        lemma_slot_keep(x, lw, fw, wr);
        lemma_slot_unprotect(x1);
        lemma_unprotect_keep(x1, true);
        let y1 = step_fn(y, lt, ft, wr);
        lemma_unprotect_keep(y1, false);
        if y.chosen {
            lemma_slot_keep(y, lt, ft, wr);
            lemma_slot_step(y, lt, ft, wr);
            if y.protected {
                if lt {
                    lemma_end_local_noop(slot_node(x), slot_node(y));
                    assert(slot_node(y1) == slot_node(y));
                } else if ft {
                    lemma_slot_summ(y, lt, ft, wr);
                }
                assert(slot_summ(y1) == slot_summ(y));
            }
            if y.anc & 1u8 != 0u8 && y.protected {
                assert(kstep(slot_node(x), kind_of(lw, fw), wr) == Some(slot_node(x1)));
                lemma_anc_ok_step(slot_node(y), slot_node(x), K::N, kind_of(lw, fw), wr);
                lemma_anc_ok_unprotect(slot_node(y), slot_node(x1));
            }
        }
        assert(r.1.w == unprotect_fn(x1, true));
        assert(r.1.t == y1);
        assert(view_wt(r.1) == o1->Ok_0);
        assert(view_tw(r.1) == o2->Ok_0);
        assert(sinv(r.1));
    }
}

/// The end of the protector of a tag that is neither `W`'s nor `T`'s own reference: no access
/// reaches them.
#[verifier::spinoff_prover]
pub proof fn lemma_c_end_none(s: WatchedState, tag: u8)
    requires
        sinv(s),
        tag_inv(s, tag),
        !is_wtag(tag),
        !is_ttag(tag),
    ensures
        ({
            let r = end_fn(s, tag);
            &&& r.0 == WATCHED_OK
            &&& wm_end(view_wt(s), bits_of(tag, 1u8, 2u8), false, false) == WOut::Ok(view_wt(s))
            &&& wm_end(view_tw(s), bits_of(tag, 2u8, 1u8), false, false) == WOut::Ok(view_tw(s))
            &&& sinv(r.1)
            &&& view_wt(r.1) == view_wt(s)
            &&& view_tw(r.1) == view_tw(s)
            &&& same_wt(s, r.1)
        }),
{
    hide(end_fn);
    hide(end_skip_state);
    hide(check_fn);
    hide(step_fn);
    hide(unprotect_fn);
    lemma_end_skip(s, tag);
    lemma_end_shape(s, tag);
    let s1 = end_skip_state(s, tag);
    let r = end_fn(s, tag);
    let x = s1.w;
    let y = s1.t;
    let wr = end_wr(s1, tag);
    assert(!end_lw(s1, tag) && !end_fw(s1, tag) && !end_lt(s1, tag) && !end_ft(s1, tag));
    lemma_slot_none(x, wr);
    lemma_slot_none(y, wr);
    lemma_unprotect_keep(x, false);
    lemma_unprotect_keep(y, false);
    assert(r.1.w == x);
    assert(r.1.t == y);
}

/// The end of a protector: the code's verdict is the first view's, and both views step as the
/// watched monitor does.
pub proof fn lemma_c_end(d: IDrv, d1: WDrv, d2: WDrv, t: nat)
    requires
        irel(d, d1, d2),
        t < d.tags.len(),
    ensures
        ({
            let r = end_fn(d.s, d.tags[t as int]);
            let o1 = wm_end(d1.m, d1.bits[t as int], d1.wtag == Some(t), d1.ttag == Some(t));
            let o2 = wm_end(d2.m, d2.bits[t as int], d2.wtag == Some(t), d2.ttag == Some(t));
            &&& same_out(r.0, o1)
            &&& !(o1 is Unsup) && !(o2 is Unsup)
            &&& o1 is Ok && o2 is Ok ==> irel(IDrv { s: r.1, ..d }, WDrv { m: o1->Ok_0, ..d1 },
                WDrv { m: o2->Ok_0, ..d2 })
        }),
{
    hide(end_fn);
    hide(wm_end);
    reveal(irel);
    let s = d.s;
    let tag = d.tags[t as int];
    assert(tag_inv(s, tag));
    assert(d1.bits[t as int] == bits_of(tag, 1u8, 2u8));
    assert(d2.bits[t as int] == bits_of(tag, 2u8, 1u8));
    assert((d1.wtag == Some(t)) == is_wtag(tag));
    assert((d1.ttag == Some(t)) == is_ttag(tag));
    let r = end_fn(s, tag);
    if is_wtag(tag) {
        lemma_c_end_w(s, tag);
    } else if is_ttag(tag) {
        lemma_c_end_t(s, tag);
    } else {
        lemma_c_end_none(s, tag);
        reveal(wm_end);
    }
    let o1 = wm_end(d1.m, d1.bits[t as int], d1.wtag == Some(t), d1.ttag == Some(t));
    let o2 = wm_end(d2.m, d2.bits[t as int], d2.wtag == Some(t), d2.ttag == Some(t));
    if o1 is Ok && o2 is Ok {
        assert forall|i: int| #![trigger d.tags[i]] 0 <= i < d.tags.len() implies tag_inv(r.1,
            d.tags[i]) by {
            lemma_same_wt(s, r.1, d.tags[i]);
        }
        assert(irel(IDrv { s: r.1, ..d }, WDrv { m: o1->Ok_0, ..d1 }, WDrv { m: o2->Ok_0, ..d2 }));
    }
}

/// A deallocation: a write access, then undefined behavior if `w` is strongly protected and
/// initialized.
pub proof fn lemma_c_dealloc(d: IDrv, d1: WDrv, d2: WDrv, p: TPtr)
    requires
        irel(d, d1, d2),
        !(p is Int),
    ensures
        ({
            let r = dealloc_fn(d.s, itag(d, p));
            let o1 = wm_dealloc(d1.m, wptr(d1, p));
            let o2 = wm_dealloc(d2.m, wptr(d2, p));
            &&& same_out(r.0, o1)
            &&& (o2 is Unsup) == (o1 is Unsup)
            &&& o1 is Ok && o2 is Ok ==> irel(IDrv { s: r.1, ..d }, WDrv { m: o1->Ok_0, ..d1 },
                WDrv { m: o2->Ok_0, ..d2 })
        }),
{
    hide(access_fn);
    lemma_c_access(d, d1, d2, p, true);
}

// ---------------------------------------------------------------------------------------------
// Exposure
// ---------------------------------------------------------------------------------------------

/// Without wildcard trees, every tag of a slot exposes the slot.
pub proof fn lemma_expose_slot_nt(s: WatchedState, k: u8, hi: u8)
    requires
        s.tree_count == 0,
    ensures
        expose_slot_ok(s, k, hi),
{
    assert(0u8 & (1u8 << k) == 0u8) by (bit_vector);
}

/// The slot of a tag with `hi` its kind and slot.
pub open spec fn hi_slot(hi: u8) -> u8 {
    if hi <= 4u8 {
        (hi - 1) as u8
    } else {
        (hi - 5) as u8
    }
}

/// The exposure of a slot's tag, without wildcard trees.
pub proof fn lemma_expose_fn_slot(s: WatchedState, tag: u8)
    requires
        s.tree_count == 0,
        !(tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG),
        !(tag > 0xE0),
        tag & 15u8 != 0u8,
        tag >> 4u8 >= 1u8 && tag >> 4u8 <= 8u8,
    ensures
        expose_fn(s, tag, true) == (true, expose_slot_fn(s, hi_slot(tag >> 4u8))),
{
    hide(expose_slot_fn);
    let hi = tag >> 4u8;
    lemma_expose_slot_nt(s, hi_slot(hi), hi);
}

/// The exposure of the root's tag, without wildcard trees.
pub proof fn lemma_expose_fn_root(s: WatchedState, tag: u8)
    requires
        s.tree_count == 0,
        tag & 15u8 == 0u8,
        tag >> 4u8 == 0u8,
    ensures
        expose_fn(s, tag, true) == (true, WatchedState { root_exposed: true, ..s }),
{
    hide(expose_slot_fn);
    hide(expose_slot_ok);
    assert(tag == 0u8) by (bit_vector)
        requires
            tag & 15u8 == 0u8,
            tag >> 4u8 == 0u8,
    ;
}

/// The other exposures.
pub proof fn lemma_expose_fn_rest(s: WatchedState, tag: u8)
    requires
        (tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG || tag > 0xE0) || (!(tag & 15u8
            == 0u8 && tag >> 4u8 == 0u8) && !(tag & 15u8 != 0u8 && tag >> 4u8 >= 1u8 && tag >> 4u8
            <= 8u8)),
    ensures
        expose_fn(s, tag, true) == if tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG {
            (true, s)
        } else if tag > 0xE0 {
            (true, WatchedState { unknown_exposed: true, ..s })
        } else if !(s.e1.chosen && s.e1.exposed) || !(s.e2.chosen && s.e2.exposed) {
            (false, s)
        } else {
            (true, WatchedState { many_exposed: true, ..s })
        },
{
    hide(expose_slot_fn);
    hide(expose_slot_ok);
}

/// The exposure of a pointer, when the code does not stop the run (`watched_expose` returns
/// true): something is exposed, and nothing else changes for the views.
#[verifier::spinoff_prover]
pub proof fn lemma_c_expose_known(s: WatchedState, tag: u8)
    requires
        sinv(s),
        tag == WATCHED_UNKNOWN_TAG || tag_inv(s, tag),
        expose_fn(s, tag, true).0,
    ensures
        ({
            let s2 = expose_fn(s, tag, true).1;
            &&& sinv(s2)
            &&& view_wt(s2) == (WMon { exposed: true, ..view_wt(s) })
            &&& view_tw(s2) == (WMon { exposed: true, ..view_tw(s) })
            &&& same_wt(s, s2)
        }),
{
    hide(expose_fn);
    hide(expose_slot_fn);
    let below = tag & 15u8;
    let hi = tag >> 4u8;
    // No wildcard tree: a `Cell` mark exposes its slot, the root's exposure is the old one.
    if (tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG) || tag > 0xE0 {
        lemma_expose_fn_rest(s, tag);
    } else if below == 0u8 && hi == 0u8 {
        lemma_expose_fn_root(s, tag);
    } else if below != 0u8 && hi >= 1u8 && hi <= 8u8 {
        lemma_expose_fn_slot(s, tag);
        let k = hi_slot(hi);
        assert((k == WATCHED_W) == (hi == 1u8 || hi == 5u8));
        assert((k == WATCHED_T) == (hi == 2u8 || hi == 6u8));
        assert((k == WATCHED_E1) == (hi == 3u8 || hi == 7u8));
        assert((k == WATCHED_E2) == (hi == 4u8 || hi == 8u8));
        assert(k == WATCHED_W ==> s.w.chosen);
        assert(k == WATCHED_T ==> s.t.chosen);
        lemma_c_expose_slot(s, k);
    } else {
        lemma_expose_fn_rest(s, tag);
    }
}

/// The exposure of slot `k`.
#[verifier::spinoff_prover]
pub proof fn lemma_c_expose_slot(s: WatchedState, k: u8)
    requires
        sinv(s),
        k <= 3u8,
        k == WATCHED_W ==> s.w.chosen,
        k == WATCHED_T ==> s.t.chosen,
        k == WATCHED_E1 ==> s.e1.chosen,
        k == WATCHED_E2 ==> s.e2.chosen,
    ensures
        ({
            let s2 = expose_slot_fn(s, k);
            &&& sinv(s2)
            &&& view_wt(s2) == (WMon { exposed: true, ..view_wt(s) })
            &&& view_tw(s2) == (WMon { exposed: true, ..view_tw(s) })
            &&& same_wt(s, s2)
        }),
{
}

/// An exposure: both views record it.
pub proof fn lemma_c_expose(d: IDrv, d1: WDrv, d2: WDrv, p: TPtr)
    requires
        irel(d, d1, d2),
        !(p is Int),
        expose_fn(d.s, itag(d, p), true).0,
    ensures
        irel(IDrv { s: expose_fn(d.s, itag(d, p), true).1, ..d }, WDrv {
            m: wm_expose(d1.m, wptr(d1, p)),
            ..d1
        }, WDrv { m: wm_expose(d2.m, wptr(d2, p)), ..d2 }),
{
    hide(expose_fn);
    reveal(irel);
    let s = d.s;
    let tag = itag(d, p);
    if p is Tag && p->Tag_0 < d.tags.len() {
        let e = p->Tag_0 as int;
        assert(tag == d.tags[e]);
        assert(tag_inv(s, tag));
    } else {
        assert(tag == WATCHED_UNKNOWN_TAG);
    }
    lemma_c_expose_known(s, tag);
    let s2 = expose_fn(s, tag, true).1;
    assert forall|i: int| #![trigger d.tags[i]] 0 <= i < d.tags.len() implies tag_inv(s2,
        d.tags[i]) by {
        lemma_same_wt(s, s2, d.tags[i]);
    }
}

// ---------------------------------------------------------------------------------------------
// Runs
// ---------------------------------------------------------------------------------------------

/// One event of the code, as the instrumentation emits it at the tracked byte, and the code it
/// reports. A retag is its read through the parent (instrumentation assumption A1: the read
/// comes first, and exactly when the tree's retag reads), then `watched_new_borrow` with the
/// choice `ch(n)` for the tag `n` it creates. A protector end passes the tag the retag of the
/// protected argument returned (assumption A2).
pub open spec fn istep(ch: spec_fn(nat) -> u8, d: IDrv, ev: TEv, code: u8, d2: IDrv) -> bool {
    match ev {
        TEv::Access(p, wr) => {
            let r = access_fn(d.s, itag(d, p), wr);
            code == r.0 && d2 == IDrv { s: r.1, ..d }
        },
        TEv::Retag(p, g) => {
            let tag = itag(d, p);
            let rd = if g.covers && !new_is_cell(g) {
                access_fn(d.s, tag, false)
            } else {
                (WATCHED_OK, d.s)
            };
            let n = d.tags.len();
            &&& code == rd.0
            &&& nb_state(rd.1, d2.s, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, g.is_strong, ch(n))
            &&& d2 == inew(ch(n), IDrv { s: rd.1, ..d }, p, g, d2.s)
        },
        TEv::EndProt(t) => if t < d.tags.len() {
            let r = end_fn(d.s, d.tags[t as int]);
            code == r.0 && d2 == IDrv { s: r.1, ..d }
        } else {
            code == WATCHED_OK && d2 == d
        },
        TEv::Dealloc(p) => {
            let r = dealloc_fn(d.s, itag(d, p));
            code == r.0 && d2 == IDrv { s: r.1, ..d }
        },
        TEv::Expose(p) => {
            let r = expose_fn(d.s, itag(d, p), true);
            r.0 && code == WATCHED_OK && d2 == IDrv { s: r.1, ..d }
        },
    }
}

/// The verdict of a code for a step of the watched monitor's driver.
pub open spec fn same_dout(c: u8, o: DOut) -> bool {
    &&& (c == WATCHED_OK) == (o is Ok)
    &&& o is Ub ==> code_ub(c)
    &&& o is Unsup ==> code_unsup(c)
}

pub proof fn lemma_irel_lens(d: IDrv, d1: WDrv, d2: WDrv)
    requires
        irel(d, d1, d2),
    ensures
        d1.bits.len() == d.tags.len(),
        d2.bits.len() == d.tags.len(),
        d.fw.len() == d.tags.len(),
        d.ft.len() == d.tags.len(),
{
    reveal(irel);
}

/// The premises of a step lemma.
pub open spec fn step_pre(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool,
    pt: spec_fn(nat) -> bool, d: IDrv, d1: WDrv, d2: WDrv, ev: TEv, code: u8, di: IDrv) -> bool {
    &&& irel(d, d1, d2)
    &&& istep(ch, d, ev, code, di)
    &&& no_int_ev(ev)
    &&& di.tags.len() == d.tags.len() + 1 ==> pw(d.tags.len()) == di.fw[d.tags.len() as int]
        && pt(d.tags.len()) == di.ft[d.tags.len() as int]
}

/// The conclusions of a step lemma.
pub open spec fn step_post(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, d1: WDrv,
    d2: WDrv, ev: TEv, code: u8, di: IDrv) -> bool {
    &&& same_dout(code, drv_step(pw, pt, d1, ev))
    &&& drv_step(pw, pt, d1, ev) is Ok && drv_step(pt, pw, d2, ev) is Ok ==> irel(di, drv_step(pw,
        pt, d1, ev)->Ok_0, drv_step(pt, pw, d2, ev)->Ok_0)
}

pub proof fn lemma_c_step_access(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool,
    pt: spec_fn(nat) -> bool, d: IDrv, d1: WDrv, d2: WDrv, ev: TEv, code: u8, di: IDrv)
    requires
        step_pre(ch, pw, pt, d, d1, d2, ev, code, di),
        ev is Access,
    ensures
        step_post(pw, pt, d1, d2, ev, code, di),
{
    hide(access_fn);
    lemma_c_access(d, d1, d2, ev->Access_0, ev->Access_1);
}

pub proof fn lemma_c_step_end(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool,
    pt: spec_fn(nat) -> bool, d: IDrv, d1: WDrv, d2: WDrv, ev: TEv, code: u8, di: IDrv)
    requires
        step_pre(ch, pw, pt, d, d1, d2, ev, code, di),
        ev is EndProt,
    ensures
        step_post(pw, pt, d1, d2, ev, code, di),
{
    hide(end_fn);
    lemma_irel_lens(d, d1, d2);
    let t = ev->EndProt_0;
    if t < d.tags.len() {
        lemma_c_end(d, d1, d2, t);
    } else {
        reveal(irel);
    }
}

pub proof fn lemma_c_step_dealloc(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool,
    pt: spec_fn(nat) -> bool, d: IDrv, d1: WDrv, d2: WDrv, ev: TEv, code: u8, di: IDrv)
    requires
        step_pre(ch, pw, pt, d, d1, d2, ev, code, di),
        ev is Dealloc,
    ensures
        step_post(pw, pt, d1, d2, ev, code, di),
{
    hide(dealloc_fn);
    lemma_c_dealloc(d, d1, d2, ev->Dealloc_0);
}

#[verifier::spinoff_prover]
pub proof fn lemma_c_step_retag(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool,
    pt: spec_fn(nat) -> bool, d: IDrv, d1: WDrv, d2: WDrv, ev: TEv, code: u8, di: IDrv)
    requires
        step_pre(ch, pw, pt, d, d1, d2, ev, code, di),
        ev is Retag,
    ensures
        step_post(pw, pt, d1, d2, ev, code, di),
{
    hide(access_fn);
    hide(end_fn);
    hide(dealloc_fn);
    hide(expose_fn);
    let p = ev->Retag_0;
    let g = ev->Retag_1;
    lemma_irel_lens(d, d1, d2);
    let n = d.tags.len();
    lemma_drv_retag(pw, pt, d1, p, g);
    lemma_drv_retag(pt, pw, d2, p, g);
    let tag = itag(d, p);
    let rdd = g.covers && !new_is_cell(g);
    let rd = if rdd {
        access_fn(d.s, tag, false)
    } else {
        (WATCHED_OK, d.s)
    };
    let o1 = wm_access(d1.m, wptr(d1, p), false);
    let o2 = wm_access(d2.m, wptr(d2, p), false);
    if rdd {
        lemma_c_access(d, d1, d2, p, false);
    }
    if rd.0 == WATCHED_OK {
        let dm = IDrv { s: rd.1, ..d };
        let e1 = if rdd { WDrv { m: o1->Ok_0, ..d1 } } else { d1 };
        let e2 = if rdd { WDrv { m: o2->Ok_0, ..d2 } } else { d2 };
        if drv_step(pt, pw, d2, ev) is Ok {
            assert(irel(dm, e1, e2));
            assert(itag(dm, p) == tag);
            if tag != WATCHED_UNKNOWN_TAG {
                reveal(irel);
                let e = p->Tag_0 as int;
                assert(tag == dm.tags[e]);
                assert(tag_inv(rd.1, tag));
                lemma_c_new_known(rd.1, di.s, tag, g, ch(n));
                assert(di.tags.len() == n + 1);
            }
            lemma_c_new(dm, e1, e2, p, g, ch(n), di.s, pw(n), pt(n));
        }
    }
}

pub proof fn lemma_c_step_expose(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool,
    pt: spec_fn(nat) -> bool, d: IDrv, d1: WDrv, d2: WDrv, ev: TEv, code: u8, di: IDrv)
    requires
        step_pre(ch, pw, pt, d, d1, d2, ev, code, di),
        ev is Expose,
    ensures
        step_post(pw, pt, d1, d2, ev, code, di),
{
    hide(expose_fn);
    lemma_c_expose(d, d1, d2, ev->Expose_0);
}

/// One event: the code's verdict is the first view's, and both views step as the watched
/// monitor does, when the views' choices are the slots the code fills.
pub proof fn lemma_c_step(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool,
    pt: spec_fn(nat) -> bool, d: IDrv, d1: WDrv, d2: WDrv, ev: TEv, code: u8, di: IDrv)
    requires
        step_pre(ch, pw, pt, d, d1, d2, ev, code, di),
    ensures
        step_post(pw, pt, d1, d2, ev, code, di),
{
    match ev {
        TEv::Access(..) => lemma_c_step_access(ch, pw, pt, d, d1, d2, ev, code, di),
        TEv::Retag(..) => lemma_c_step_retag(ch, pw, pt, d, d1, d2, ev, code, di),
        TEv::EndProt(..) => lemma_c_step_end(ch, pw, pt, d, d1, d2, ev, code, di),
        TEv::Dealloc(..) => lemma_c_step_dealloc(ch, pw, pt, d, d1, d2, ev, code, di),
        TEv::Expose(..) => lemma_c_step_expose(ch, pw, pt, d, d1, d2, ev, code, di),
    }
}

/// The code's initial state: `watched_initialize`, and the root's tag.
pub open spec fn iinit(d: IDrv) -> bool {
    &&& winit_rel(d.s, d.s.tracked_object_id, d.s.tracked_offset)
    &&& d.tags == seq![WATCHED_ROOT_TAG]
    &&& d.fw == seq![false]
    &&& d.ft == seq![false]
}

/// A run of the code on the events `evs` with the choices `ch`: its states and its codes.
pub open spec fn itrace(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<IDrv>, codes: Seq<u8>)
    -> bool {
    &&& tr.len() == evs.len() + 1
    &&& codes.len() == evs.len()
    &&& iinit(tr[0])
    &&& forall|k: int|
        0 <= k < evs.len() ==> #[trigger] istep(ch, tr[k], evs[k], codes[k], tr[k + 1])
}

/// The views' choices are the slots the code fills.
pub open spec fn choices_ok(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, tr: Seq<IDrv>)
    -> bool {
    forall|k: int, n: int|
        #![trigger tr[k].fw[n]]
        0 <= k < tr.len() && 0 <= n < tr[k].fw.len() && n < tr[k].ft.len() ==> pw(n as nat)
            == tr[k].fw[n] && pt(n as nat) == tr[k].ft[n]
}

/// A step keeps the tags and fills, or adds one of each.
pub proof fn lemma_istep_lens(ch: spec_fn(nat) -> u8, d: IDrv, ev: TEv, code: u8, di: IDrv)
    requires
        istep(ch, d, ev, code, di),
    ensures
        (di.tags == d.tags && di.fw == d.fw && di.ft == d.ft) || (di.tags.len() == d.tags.len() + 1
            && di.fw == d.fw.push(di.fw.last()) && di.ft == d.ft.push(di.ft.last())
            && di.tags == d.tags.push(di.tags.last())),
{
    hide(access_fn);
    hide(end_fn);
    hide(dealloc_fn);
    hide(expose_fn);
}

pub proof fn lemma_irel_init(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, d: IDrv)
    requires
        iinit(d),
        !pw(0),
        !pt(0),
    ensures
        irel(d, drv_init(pw, pt), drv_init(pt, pw)),
{
    reveal(irel);
    assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8 && 0u8 & 15u8 == 0u8) by (bit_vector);
    let s = d.s;
    assert(s.w == slot_empty_fn() && s.t == slot_empty_fn());
    assert(drv_init(pw, pt).bits[0] == bits_of(0u8, 1u8, 2u8));
    assert(drv_init(pt, pw).bits[0] == bits_of(0u8, 2u8, 1u8));
    assert(d.tags[0] == 0u8);
    assert(tag_inv(s, 0u8));
}

/// The induction: on every prefix the tree accepts, the code reported `OK` at every event, and
/// its views are the two watched monitors' states.
pub proof fn lemma_irun(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool,
    evs: Seq<TEv>, tr: Seq<IDrv>, codes: Seq<u8>, k: nat)
    requires
        itrace(ch, evs, tr, codes),
        no_int(evs),
        choices_ok(pw, pt, tr),
        k <= evs.len(),
        tree_ok(evs.take(k as int)),
    ensures
        drv_run(pw, pt, evs.take(k as int)) is Ok,
        drv_run(pt, pw, evs.take(k as int)) is Ok,
        irel(tr[k as int], drv_run(pw, pt, evs.take(k as int))->Ok_0, drv_run(pt, pw, evs.take(
            k as int))->Ok_0),
        forall|j: int| 0 <= j < k ==> codes[j] == WATCHED_OK,
    decreases k,
{
    hide(istep);
    if k == 0 {
        assert(evs.take(0) =~= Seq::<TEv>::empty());
        assert(tr[0].fw[0] == false && tr[0].ft[0] == false);
        assert(!pw(0) && !pt(0));
        lemma_irel_init(pw, pt, tr[0]);
    } else {
        let k1 = (k - 1) as nat;
        let pre = evs.take(k1 as int);
        let cur = evs.take(k as int);
        assert(cur.drop_last() =~= pre);
        assert(cur.last() == evs[k1 as int]);
        lemma_tree_prefix(cur);
        lemma_irun(ch, pw, pt, evs, tr, codes, k1);
        assert(no_int(cur)) by {
            assert forall|i: int| 0 <= i < cur.len() implies #[trigger] no_int_ev(cur[i]) by {
                assert(cur[i] == evs[i]);
            }
        }
        theorem_exact_noint(pw, pt, cur);
        theorem_exact_noint(pt, pw, cur);
        let d1 = drv_run(pw, pt, pre)->Ok_0;
        let d2 = drv_run(pt, pw, pre)->Ok_0;
        assert(drv_run(pw, pt, cur) == drv_step(pw, pt, d1, evs[k1 as int]));
        assert(drv_run(pt, pw, cur) == drv_step(pt, pw, d2, evs[k1 as int]));
        let d = tr[k1 as int];
        let di = tr[k1 as int + 1];
        assert(di == tr[k as int]);
        assert(istep(ch, tr[k1 as int], evs[k1 as int], codes[k1 as int], tr[k1 as int + 1]));
        lemma_istep_lens(ch, d, evs[k1 as int], codes[k1 as int], di);
        lemma_irel_lens(d, d1, d2);
        if di.tags.len() == d.tags.len() + 1 {
            let n = d.tags.len() as int;
            assert(di.fw[n] == di.fw.last() && di.ft[n] == di.ft.last());
            assert(pw(n as nat) == di.fw[n]);
        }
        assert(no_int_ev(evs[k1 as int]));
        lemma_c_step(ch, pw, pt, d, d1, d2, evs[k1 as int], codes[k1 as int], di);
    }
}

/// The slots a run of the code fills, as the views' choices: tag `n` is watched as `w` (as `t`)
/// if the retag that created it filled `W` (`T`).
pub open spec fn fills_w(tr: Seq<IDrv>) -> spec_fn(nat) -> bool {
    |n: nat| n < tr.last().fw.len() && tr.last().fw[n as int]
}

pub open spec fn fills_t(tr: Seq<IDrv>) -> spec_fn(nat) -> bool {
    |n: nat| n < tr.last().ft.len() && tr.last().ft[n as int]
}

/// The fills only grow along a run.
pub proof fn lemma_fills_step(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<IDrv>,
    codes: Seq<u8>, k: int)
    requires
        itrace(ch, evs, tr, codes),
        0 <= k < evs.len(),
    ensures
        tr[k].fw.len() <= tr[k + 1].fw.len(),
        tr[k].ft.len() <= tr[k + 1].ft.len(),
        forall|n: int|
            #![trigger tr[k].fw[n]]
            0 <= n < tr[k].fw.len() ==> tr[k + 1].fw[n] == tr[k].fw[n],
        forall|n: int|
            #![trigger tr[k].ft[n]]
            0 <= n < tr[k].ft.len() ==> tr[k + 1].ft[n] == tr[k].ft[n],
{
    hide(istep);
    assert(istep(ch, tr[k], evs[k], codes[k], tr[k + 1]));
    lemma_istep_lens(ch, tr[k], evs[k], codes[k], tr[k + 1]);
}

pub proof fn lemma_fills_grow2(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<IDrv>,
    codes: Seq<u8>, k: int, j: int)
    requires
        itrace(ch, evs, tr, codes),
        0 <= k <= j < tr.len(),
    ensures
        tr[k].fw.len() <= tr[j].fw.len(),
        tr[k].ft.len() <= tr[j].ft.len(),
        forall|n: int|
            #![trigger tr[k].fw[n]]
            0 <= n < tr[k].fw.len() ==> tr[j].fw[n] == tr[k].fw[n],
        forall|n: int|
            #![trigger tr[k].ft[n]]
            0 <= n < tr[k].ft.len() ==> tr[j].ft[n] == tr[k].ft[n],
    decreases j - k,
{
    if j > k {
        lemma_fills_grow2(ch, evs, tr, codes, k, j - 1);
        lemma_fills_step(ch, evs, tr, codes, j - 1);
        assert(j - 1 + 1 == j);
        assert forall|n: int| #![trigger tr[k].fw[n]] 0 <= n < tr[k].fw.len() implies tr[j].fw[n]
            == tr[k].fw[n] by {
            assert(tr[j - 1].fw[n] == tr[k].fw[n]);
            assert(tr[j - 1 + 1].fw[n] == tr[j - 1].fw[n]);
        }
        assert forall|n: int| #![trigger tr[k].ft[n]] 0 <= n < tr[k].ft.len() implies tr[j].ft[n]
            == tr[k].ft[n] by {
            assert(tr[j - 1].ft[n] == tr[k].ft[n]);
            assert(tr[j - 1 + 1].ft[n] == tr[j - 1].ft[n]);
        }
    }
}

pub proof fn lemma_fills_ok(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<IDrv>, codes: Seq<u8>)
    requires
        itrace(ch, evs, tr, codes),
    ensures
        choices_ok(fills_w(tr), fills_t(tr), tr),
{
    assert forall|k: int, n: int|
        #![trigger tr[k].fw[n]]
        0 <= k < tr.len() && 0 <= n < tr[k].fw.len() && n < tr[k].ft.len() implies fills_w(tr)(
        n as nat) == tr[k].fw[n] && fills_t(tr)(n as nat) == tr[k].ft[n] by {
        lemma_fills_grow2(ch, evs, tr, codes, k, tr.len() - 1);
        assert(tr[tr.len() - 1] == tr.last());
    }
}

// =============================================================================================
// The theorems at code level
// =============================================================================================

/// Theorem 5 (the code follows the watched monitor). Take any run of the code, on events
/// without pointers created from integers (pointers may be exposed), and any prefix of it that
/// the tree semantics accepts. Then:
/// - the code reported `OK` at every event of the prefix;
/// - its view of `W` and `T` is the state of the watched monitor that watches `W`'s tag as `w`
///   and `T`'s as `t`, with the choices the code made (`fills_w`, `fills_t`); its view of `T`
///   and `W` is the state of the monitor that watches them the other way round;
/// - at the next event, the code reports what that first monitor reports.
pub proof fn theorem_code_follows(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<IDrv>,
    codes: Seq<u8>, k: nat)
    requires
        itrace(ch, evs, tr, codes),
        no_int(evs),
        k <= evs.len(),
        tree_ok(evs.take(k as int)),
    ensures
        forall|j: int| 0 <= j < k ==> codes[j] == WATCHED_OK,
        drv_run(fills_w(tr), fills_t(tr), evs.take(k as int)) is Ok,
        drv_run(fills_t(tr), fills_w(tr), evs.take(k as int)) is Ok,
        view_wt(tr[k as int].s) == drv_run(fills_w(tr), fills_t(tr), evs.take(k as int))->Ok_0.m,
        view_tw(tr[k as int].s) == drv_run(fills_t(tr), fills_w(tr), evs.take(k as int))->Ok_0.m,
        k < evs.len() ==> same_dout(codes[k as int], drv_run(fills_w(tr), fills_t(tr), evs.take(
            k as int + 1))),
{
    hide(istep);
    let pw = fills_w(tr);
    let pt = fills_t(tr);
    lemma_fills_ok(ch, evs, tr, codes);
    lemma_irun(ch, pw, pt, evs, tr, codes, k);
    let d1 = drv_run(pw, pt, evs.take(k as int))->Ok_0;
    let d2 = drv_run(pt, pw, evs.take(k as int))->Ok_0;
    assert(view_wt(tr[k as int].s) == d1.m && view_tw(tr[k as int].s) == d2.m) by {
        reveal(irel);
    }
    if k < evs.len() {
        let cur = evs.take(k as int + 1);
        assert(cur.drop_last() =~= evs.take(k as int));
        assert(cur.last() == evs[k as int]);
        assert(drv_run(pw, pt, cur) == drv_step(pw, pt, d1, evs[k as int]));
        let d = tr[k as int];
        let di = tr[k as int + 1];
        assert(istep(ch, tr[k as int], evs[k as int], codes[k as int], tr[k as int + 1]));
        lemma_istep_lens(ch, d, evs[k as int], codes[k as int], di);
        lemma_irel_lens(d, d1, d2);
        if di.tags.len() == d.tags.len() + 1 {
            let n = d.tags.len() as int;
            assert(di.fw[n] == di.fw.last() && di.ft[n] == di.ft.last());
            assert(pw(n as nat) == di.fw[n]);
        }
        assert(no_int_ev(evs[k as int]));
        lemma_c_step(ch, pw, pt, d, d1, d2, evs[k as int], codes[k as int], di);
    }
}

/// Theorem 6 (no false alarm, code level). In a run without pointers created from integers, if
/// the tree semantics accepts the run up to and including an event, the code reports `OK` at
/// every event up to it, whatever its choices.
pub proof fn theorem_code_no_false_alarm(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<IDrv>,
    codes: Seq<u8>, k: nat)
    requires
        itrace(ch, evs, tr, codes),
        no_int(evs),
        k <= evs.len(),
        tree_ok(evs.take(k as int)),
    ensures
        forall|j: int| 0 <= j < k ==> codes[j] == WATCHED_OK,
{
    theorem_code_follows(ch, evs, tr, codes, k);
}

/// Theorem 7 (the same event, the same kind, code level). In a run without pointers created
/// from integers, on a prefix the tree semantics accepts: if the code reports the next event as
/// undefined behavior, the tree rejects that event as undefined behavior; if as unsupported, the
/// tree rejects it as unsupported; if the tree accepts it, the code reports `OK`.
pub proof fn theorem_code_same_event(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<IDrv>,
    codes: Seq<u8>, k: nat)
    requires
        itrace(ch, evs, tr, codes),
        no_int(evs),
        k < evs.len(),
        tree_ok(evs.take(k as int)),
    ensures
        code_ub(codes[k as int]) ==> tree_run(evs.take(k as int + 1)) is Ub,
        code_unsup(codes[k as int]) ==> tree_run(evs.take(k as int + 1)) is Unsup,
        tree_ok(evs.take(k as int + 1)) ==> codes[k as int] == WATCHED_OK,
{
    let pw = fills_w(tr);
    let pt = fills_t(tr);
    theorem_code_follows(ch, evs, tr, codes, k);
    let pre = evs.take(k as int);
    let cur = evs.take(k as int + 1);
    assert(cur.drop_last() =~= pre);
    assert(cur.last() == evs[k as int]);
    assert(no_int(pre)) by {
        assert forall|i: int| 0 <= i < pre.len() implies #[trigger] no_int_ev(pre[i]) by {
            assert(pre[i] == evs[i]);
        }
    }
    lemma_sim_run(pw, pt, pre);
    lemma_no_wild_run(pw, pt, pre);
    let a = tree_run(pre)->Ok_0;
    let d = drv_run(pw, pt, pre)->Ok_0;
    assert(no_int_ev(evs[k as int]));
    lemma_noint_step(pw, pt, a, d, evs[k as int]);
    assert(tree_run(cur) == tree_step(a, evs[k as int]));
    assert(drv_run(pw, pt, cur) == drv_step(pw, pt, d, evs[k as int]));
    if tree_ok(cur) {
        theorem_code_follows(ch, evs, tr, codes, k + 1);
    }
}

// =============================================================================================
// The instrumentation's calls, and its assumptions
// =============================================================================================

/// A call the instrumentation makes to the monitor at the tracked byte (after
/// `watched_covers`): `watched_access`, `watched_new_borrow`, `watched_end_protector`,
/// `watched_dealloc`, `watched_expose`.
pub enum ICall {
    Access { tag: u8, wr: bool },
    NewBorrow { parent: u8, in_object: bool, g: Retag, choice: u8 },
    EndProtector { tag: u8 },
    Dealloc { tag: u8 },
    Expose { tag: u8, in_tracked: bool },
}

/// One call: the code it reports, the tag it returns (`watched_new_borrow`; 0 for the others),
/// and the state after it, as Part A proves the code computes them.
pub open spec fn icall(s: WatchedState, c: ICall, code: u8, ret: u8, s2: WatchedState) -> bool {
    match c {
        ICall::Access { tag, wr } => code == access_fn(s, tag, wr).0 && s2 == access_fn(s, tag,
            wr).1 && ret == 0,
        ICall::NewBorrow { parent, in_object, g, choice } => code == WATCHED_OK && nb_state(s,
            s2, parent, in_object, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, choice) && ret == nb_tag(s, parent, in_object, g.covers, g.in_cell,
            g.freeze, g.is_shared, g.is_protected, choice),
        ICall::EndProtector { tag } => code == end_fn(s, tag).0 && s2 == end_fn(s, tag).1 && ret
            == 0,
        ICall::Dealloc { tag } => code == dealloc_fn(s, tag).0 && s2 == dealloc_fn(s, tag).1
            && ret == 0,
        ICall::Expose { tag, in_tracked } => expose_fn(s, tag, in_tracked) == (true, s2) && code
            == WATCHED_OK && ret == 0,
    }
}

/// The calls of one event and the code's run on them.
pub struct IEv {
    pub calls: Seq<ICall>,
    pub codes: Seq<u8>,
    pub rets: Seq<u8>,
    pub states: Seq<WatchedState>,
}

pub open spec fn iev_ok(s: WatchedState, e: IEv) -> bool {
    &&& e.codes.len() == e.calls.len()
    &&& e.rets.len() == e.calls.len()
    &&& e.states.len() == e.calls.len() + 1
    &&& e.states[0] == s
    &&& forall|i: int|
        0 <= i < e.calls.len() ==> #[trigger] icall(e.states[i], e.calls[i], e.codes[i], e.rets[i],
            e.states[i + 1])
}

/// What an event reports: its first call's code (a retag's read; its new borrow reports `OK`).
pub open spec fn iev_code(e: IEv) -> u8 {
    if e.calls.len() == 0 {
        WATCHED_OK
    } else {
        e.codes[0]
    }
}

/// A1 (instrumentation). A retag emits its read through the parent first, exactly when the
/// tree's retag reads the location (the location is in the new reference's range and not in a
/// shared reference's `UnsafeCell`), then `watched_new_borrow` for a reference into the tracked
/// allocation, with the harness's choice `ch(n)` for the tag `n` it creates.
pub open spec fn a1_retag(ch: spec_fn(nat) -> u8, d: IDrv, ev: TEv, calls: Seq<ICall>) -> bool {
    ev is Retag ==> {
        let p = ev->Retag_0;
        let g = ev->Retag_1;
        let tag = itag(d, p);
        let nb = ICall::NewBorrow { parent: tag, in_object: true, g, choice: ch(d.tags.len()) };
        calls == (if g.covers && !new_is_cell(g) {
            seq![ICall::Access { tag, wr: false }, nb]
        } else {
            seq![nb]
        })
    }
}

/// A2 (instrumentation). The end of a protector passes the tag the retag of the protected
/// argument returned, so the code knows whether it ends `W`'s or `T`'s protector.
pub open spec fn a2_end(d: IDrv, ev: TEv, calls: Seq<ICall>) -> bool {
    ev is EndProt ==> calls == (if ev->EndProt_0 < d.tags.len() {
        seq![ICall::EndProtector { tag: d.tags[ev->EndProt_0 as int] }]
    } else {
        Seq::<ICall>::empty()
    })
}

/// A3 (instrumentation). Tags come from the monitor: a pointer carries the tag
/// `watched_new_borrow` returned when its tag was created (the root's is `WATCHED_ROOT_TAG`),
/// a pointer created from an integer `WATCHED_EXPOSED_TAG`, one of unknown provenance
/// `WATCHED_UNKNOWN_TAG` (`itag`); an access or a deallocation passes its pointer's tag.
pub open spec fn a3_tags(d: IDrv, ev: TEv, calls: Seq<ICall>) -> bool {
    &&& ev is Access ==> calls == seq![
        ICall::Access { tag: itag(d, ev->Access_0), wr: ev->Access_1 },
    ]
    &&& ev is Dealloc ==> calls == seq![ICall::Dealloc { tag: itag(d, ev->Dealloc_0) }]
}

/// A4 (instrumentation). An exposure at the tracked location is the exposure of a pointer into
/// the tracked allocation (`in_tracked`); exposures of pointers into other allocations are not
/// events of the location.
pub open spec fn a4_expose(d: IDrv, ev: TEv, calls: Seq<ICall>) -> bool {
    ev is Expose ==> calls == seq![ICall::Expose { tag: itag(d, ev->Expose_0), in_tracked: true }]
}

/// The instrumentation's assumptions for one event.
pub open spec fn instr_ok(ch: spec_fn(nat) -> u8, d: IDrv, ev: TEv, calls: Seq<ICall>) -> bool {
    &&& a1_retag(ch, d, ev, calls)
    &&& a2_end(d, ev, calls)
    &&& a3_tags(d, ev, calls)
    &&& a4_expose(d, ev, calls)
}

/// One event of the code's run on the calls: the state after the calls, and the tag a retag's
/// new borrow returned (kept, with the slots it filled, for the later events).
pub open spec fn cstep(ch: spec_fn(nat) -> u8, d: IDrv, ev: TEv, e: IEv, d2: IDrv) -> bool {
    &&& iev_ok(d.s, e)
    &&& d2.s == e.states.last()
    &&& if ev is Retag {
        d2 == inew(ch(d.tags.len()), IDrv { s: e.states[e.calls.len() - 1], ..d }, ev->Retag_0,
            ev->Retag_1, e.states.last())
    } else {
        d2 == IDrv { s: e.states.last(), ..d }
    }
}

/// A run of the code on the calls the instrumentation makes for the events `evs`.
pub open spec fn crun(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<IDrv>, ies: Seq<IEv>) -> bool {
    &&& tr.len() == evs.len() + 1
    &&& ies.len() == evs.len()
    &&& iinit(tr[0])
    &&& forall|k: int| 0 <= k < evs.len() ==> #[trigger] cstep(ch, tr[k], evs[k], ies[k], tr[k + 1])
}

/// Under A1 to A4, one event's calls are the event of the code's run (`istep`).
pub proof fn lemma_cstep(ch: spec_fn(nat) -> u8, d: IDrv, ev: TEv, e: IEv, d2: IDrv)
    requires
        cstep(ch, d, ev, e, d2),
        instr_ok(ch, d, ev, e.calls),
    ensures
        istep(ch, d, ev, iev_code(e), d2),
{
    hide(access_fn);
    hide(end_fn);
    hide(dealloc_fn);
    hide(expose_fn);
    hide(inew);
    match ev {
        TEv::Retag(p, g) => {
            assert(icall(e.states[0], e.calls[0], e.codes[0], e.rets[0], e.states[0int + 1]));
            if g.covers && !new_is_cell(g) {
                assert(icall(e.states[1], e.calls[1], e.codes[1], e.rets[1], e.states[1int + 1]));
                assert(e.states.last() == e.states[2]);
            } else {
                assert(e.states.last() == e.states[1]);
            }
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                assert(icall(e.states[0], e.calls[0], e.codes[0], e.rets[0], e.states[0int + 1]));
                assert(e.states.last() == e.states[1]);
            } else {
                assert(e.states.last() == e.states[0]);
            }
        },
        _ => {
            assert(icall(e.states[0], e.calls[0], e.codes[0], e.rets[0], e.states[0int + 1]));
            assert(e.states.last() == e.states[1]);
        },
    }
}

/// Under A1 to A4, a run of the code on the instrumentation's calls is a run of the code on the
/// events (`itrace`), with the codes the events report.
pub proof fn lemma_crun(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<IDrv>, ies: Seq<IEv>)
    requires
        crun(ch, evs, tr, ies),
        forall|k: int| 0 <= k < evs.len() ==> #[trigger] instr_ok(ch, tr[k], evs[k], ies[k].calls),
    ensures
        itrace(ch, evs, tr, Seq::new(evs.len(), |k: int| iev_code(ies[k]))),
{
    let codes = Seq::new(evs.len(), |k: int| iev_code(ies[k]));
    assert forall|k: int| 0 <= k < evs.len() implies #[trigger] istep(ch, tr[k], evs[k], codes[k],
        tr[k + 1]) by {
        assert(cstep(ch, tr[k], evs[k], ies[k], tr[k + 1]));
        assert(instr_ok(ch, tr[k], evs[k], ies[k].calls));
        lemma_cstep(ch, tr[k], evs[k], ies[k], tr[k + 1]);
    }
}

/// Theorem 8 (the code under the instrumentation's assumptions). Take any run of the code on
/// the calls an instrumentation makes for a run of events without pointers created from
/// integers, where the calls satisfy A1 to A4. On every prefix the tree semantics
/// accepts, every event reported `OK`; at the next event, the code reports undefined behavior
/// only if the tree does, unsupported only if the tree does, and `OK` if the tree accepts.
pub proof fn theorem_instr(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<IDrv>, ies: Seq<IEv>,
    k: nat)
    requires
        crun(ch, evs, tr, ies),
        forall|j: int| 0 <= j < evs.len() ==> #[trigger] instr_ok(ch, tr[j], evs[j], ies[j].calls),
        no_int(evs),
        k < evs.len(),
        tree_ok(evs.take(k as int)),
    ensures
        forall|j: int| 0 <= j < k ==> iev_code(#[trigger] ies[j]) == WATCHED_OK,
        code_ub(iev_code(ies[k as int])) ==> tree_run(evs.take(k as int + 1)) is Ub,
        code_unsup(iev_code(ies[k as int])) ==> tree_run(evs.take(k as int + 1)) is Unsup,
        tree_ok(evs.take(k as int + 1)) ==> iev_code(ies[k as int]) == WATCHED_OK,
{
    let codes = Seq::new(evs.len(), |j: int| iev_code(ies[j]));
    lemma_crun(ch, evs, tr, ies);
    theorem_code_no_false_alarm(ch, evs, tr, codes, k);
    theorem_code_same_event(ch, evs, tr, codes, k);
    assert forall|j: int| 0 <= j < k implies iev_code(#[trigger] ies[j]) == WATCHED_OK by {
        assert(codes[j] == iev_code(ies[j]));
    }
    assert(codes[k as int] == iev_code(ies[k as int]));
}

} // verus!
