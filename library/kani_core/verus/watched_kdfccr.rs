// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Several loops and nested loops as CBMC runs Kani's check, without exposure slots: the case
//! analysis, and theorem 28.
//!
//! The case analysis is theorem 25's (`lemma_cmain`, `lemma_cloop`), with the roots of each loop
//! execution taken from the path's own snapshot, the `usable` clauses at heads and latches, and
//! a fourth goal (kind 3): the end of the first iteration of an execution, which its base pass
//! must reach. At each loop execution the path reaches, it picks the head of the goal's
//! iteration if the heads before it are good (their latch check, with the `usable` clauses,
//! passes against the snapshot, and no slot dead at the entry came back), else the iteration
//! before the first bad head, whose goal becomes its latch check or the first initialization of
//! the slot that came back. For a head `h >= 1`, the base pass runs first, with goal kind 3; a
//! base pass leaves every execution inside the first iteration at its last head, or reports.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{WatchedSlot, check_fn, slot_empty_fn, WATCHED_OK, WATCHED_UNKNOWN_TAG};
use crate::watched_compose::{no_int, no_int_ev};
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kloop::*;
use crate::watched_kloopr::*;
use crate::watched_kwild::*;
use crate::watched_kinst::*;
use crate::watched_kcontract::*;
use crate::watched_kcontractr::*;
use crate::watched_kcontract6r::*;
use crate::watched_kloops::*;
use crate::watched_kloopsr::*;
use crate::watched_kmulti6::{CCtx6, cw_of};
use crate::watched_kdfccm::*;
use crate::watched_kframes::*;
use crate::watched_knoexp::*;
use crate::watched_kcompose::lemma_m6_bit6;

verus! {

// =============================================================================================
// The setting
// =============================================================================================

/// Theorem 25's setting, with `usable` clauses that name tags older than their loop execution.
pub open spec fn csetk(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, us: spec_fn(nat) -> Seq<(nat, bool)>)
    -> bool {
    &&& cset(ch, evs, tr, codes, m, d0, lx, lp)
    &&& forall|i: nat, q: int|
        i < lx.len() && 0 <= q < us(i).len() ==> (#[trigger] us(i)[q]).0 < tree_run(evs.take(lx[
            i as int][0] as int))->Ok_0.count
}

/// The path from `d` at `p` in context `c`, before loop execution `i`, is related to the
/// instance and can reach its goal: theorem 25's `cinv`, with the roots and the `usable`
/// clauses of the context's execution in a latch goal, and the goal kind 3 (the context's end,
/// for a base pass).
pub open spec fn cinvk(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    chk: spec_fn(nat) -> u8, c: CCtx6, i: nat, p: nat, d: XDrv, g: CGoal) -> bool {
    let e = cendk(evs, lx, c);
    let a = tree_run(evs.take(p as int))->Ok_0;
    let r = rts(c.id as nat, c.snap);
    &&& csetk(ch, evs, tr, codes, m, d0, lx, lp, us)
    &&& cagree(ch, chk, evs.take(m as int + 1), tr, 0, m as int)
    &&& p <= g.pos <= m
    &&& p <= e
    &&& (g.kind == 1u8 || g.kind == 3u8 ==> g.pos == e)
    &&& (g.kind == 0u8 || g.kind == 2u8 ==> g.pos < e)
    &&& g.kind <= 3u8
    &&& crel(a, tr[p as int], d)
    &&& ckhc(d)
    &&& (c.id < 0 ==> c.it == 0)
    &&& (c.id >= 0 ==> c.id < i && c.id < lx.len() && 0 <= c.it && c.it + 1 < lx[c.id].len()
        && lx[c.id][c.it] <= p)
    &&& forall|i2: int| i <= i2 < lx.len() && #[trigger] cink(lp, i2, c) ==> p <= lx[i2][0]
    &&& (g.kind == 0u8 ==> g.pos == m)
    &&& (g.kind == 1u8 ==> c.id >= 0 && !klatch_u(tr[g.pos as int].s, c.snap.s, c.snap.tags, us(
        c.id as nat), r.0, r.1, r.2, r.3) && forall|j: int|
        0 <= j < 6 && #[trigger] kslot(c.snap.s, j).chosen ==> j < 2 && kslot(tr[p as int].s,
            j).chosen && clive(d, tr[p as int].hold[j]))
    &&& (g.kind == 2u8 ==> g.pos < m && g.t < d.tags.len() && d.tags[g.t as int]
        == WATCHED_UNKNOWN_TAG && g.t < a.count && !a.nodes[g.t].cell && !tree_run(evs.take(
        g.pos as int))->Ok_0.nodes[g.t].initialized && tree_run(evs.take(g.pos as int
        + 1))->Ok_0.nodes[g.t].initialized)
    &&& (g.kind == 3u8 ==> c.id >= 0)
}

// =============================================================================================
// The `usable` clauses along a path
// =============================================================================================

/// The `usable` clauses of two states whose `W` behaves the same, against one snapshot, agree.
pub proof fn lemma_kusable_wsim(x: KState, y: KState, e: KState, tags: Seq<u8>,
    usi: Seq<(nat, bool)>)
    requires
        x.tree_count == 0,
        y.tree_count == 0,
        e.w.chosen ==> ksim(x.w, y.w),
    ensures
        kusable_ok(x, e, tags, usi) == kusable_ok(y, e, tags, usi),
{
    assert forall|qi: int| 0 <= qi < usi.len() implies #[trigger] kusable(x, e, tags[usi[qi].0 as int],
        usi[qi].1) == kusable(y, e, tags[usi[qi].0 as int], usi[qi].1) by {
        if e.w.chosen {
            lemma_check_ksim(x.w, y.w, usi[qi].1);
        }
    }
    if kusable_ok(x, e, tags, usi) {
        assert forall|qi: int| 0 <= qi < usi.len() implies #[trigger] kusable(y, e, tags[
            usi[qi].0 as int], usi[qi].1) == WATCHED_OK by {
            assert(kusable(x, e, tags[usi[qi].0 as int], usi[qi].1) == WATCHED_OK);
        }
    }
    if kusable_ok(y, e, tags, usi) {
        assert forall|qi: int| 0 <= qi < usi.len() implies #[trigger] kusable(x, e, tags[
            usi[qi].0 as int], usi[qi].1) == WATCHED_OK by {
            assert(kusable(y, e, tags[usi[qi].0 as int], usi[qi].1) == WATCHED_OK);
        }
    }
}

/// At a loop's entry, the `usable` clauses of the unrolled run's state against the check's
/// related snapshot hold.
pub proof fn lemma_kusable_rel_refl(a: AbsState, dc: XDrv, dk: XDrv, usi: Seq<(nat, bool)>)
    requires
        crel(a, dc, dk),
    ensures
        kusable_ok(dc.s, dk.s, dk.tags, usi),
{
    lemma_crel_get(a, dc, dk, 0);
    assert(crel_slot(dc, dk, 0));
    assert(kslot(dc.s, 0) == dc.s.w && kslot(dk.s, 0) == dk.s.w);
    if dk.s.w.chosen {
        assert(ksim(dc.s.w, dk.s.w));
    }
    lemma_kusable_refl(dk.s, dk.tags, usi);
    lemma_kusable_wsim(dc.s, dk.s, dk.s, dk.tags, usi);
}

/// A path that reaches the latch of its iteration related to the instance, whose latch check
/// with the `usable` clauses against the snapshot fails, reports or fails its own.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_clatch_xu(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, p: nat, d: XDrv, e: nat, snap: XDrv,
    usi: Seq<(nat, bool)>, r: (u8, u8, u8, u8))
    requires
        cset(ch, evs, tr, codes, m, d0, lx, lp),
        p <= e <= m,
        crel(tree_run(evs.take(p as int))->Ok_0, tr[p as int], d),
        ckhc(d),
        cagree(ch, chk, evs.take(m as int + 1), tr, p as int, e as int),
        !klatch_u(tr[e as int].s, snap.s, snap.tags, usi, r.0, r.1, r.2, r.3),
        forall|j: int|
            0 <= j < 6 && #[trigger] kslot(snap.s, j).chosen ==> j < 2 && kslot(tr[p as int].s,
                j).chosen && clive(d, tr[p as int].hold[j]),
    ensures
        crep(chk, evs, rho, p, e, d) || !klatch_u(cst(chk, evs, rho, p, e, d).s, snap.s, snap.tags,
            usi, r.0, r.1, r.2, r.3),
{
    hide(crel);
    hide(cagree);
    hide(cst);
    hide(ccode);
    hide(klatch);
    hide(kusable_ok);
    if !klatch(tr[e as int].s, snap.s, r.0, r.1, r.2, r.3) {
        lemma_clatch_x(ch, evs, tr, codes, m, d0, lx, lp, rho, chk, p, d, e, snap.s, r.0, r.1, r.2, r.3);
    } else if !crep(chk, evs, rho, p, e, d) {
        assert forall|q: nat| p <= q < e implies #[trigger] ccode(chk, evs, rho, p, q, d)
            == WATCHED_OK by {}
        lemma_cseg_x(ch, evs, tr, codes, m, d0, lx, lp, rho, chk, p, e, d);
        let de = cst(chk, evs, rho, p, e, d);
        let e1 = evs.take(m as int + 1);
        let ae = tree_run(evs.take(e as int))->Ok_0;
        lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, e);
        lemma_crel_get(ae, tr[e as int], de, 0);
        if snap.s.w.chosen {
            assert(kslot(snap.s, 0) == snap.s.w);
            lemma_xhold_run(ch, e1, tr, codes, p, e, 0);
            let h0 = tr[p as int].hold[0];
            assert(clive(d, h0));
            assert(de.tags[h0 as int] == d.tags[h0 as int]);
            assert(clive(de, tr[e as int].hold[0]));
            assert(crel_slot(tr[e as int], de, 0));
            assert(kslot(tr[e as int].s, 0) == tr[e as int].s.w && kslot(de.s, 0) == de.s.w);
            assert(ksim(tr[e as int].s.w, de.s.w));
        }
        lemma_kusable_wsim(tr[e as int].s, de.s, snap.s, snap.tags, usi);
    }
}

// =============================================================================================
// The heads
// =============================================================================================

/// The head's conditions at head `hh` of a loop execution with heads `ls`, entry `b`, the
/// check's snapshot `de`, the roots `r` and the `usable` clauses `usi`: the latch check of the
/// instance with the `usable` clauses against the snapshot passes, and no slot dead at the
/// entry has come back.
pub open spec fn cgoodk(tr: Seq<XDrv>, ls: Seq<nat>, de: XDrv, b: nat, r: (u8, u8, u8, u8),
    usi: Seq<(nat, bool)>, hh: int) -> bool {
    klatch_u(tr[ls[hh] as int].s, de.s, de.tags, usi, r.0, r.1, r.2, r.3) && cnorevive(tr, de, b, ls[hh])
}

/// The first head among `h..=ht` where the head's conditions fail, if any.
pub proof fn lemma_cbadk(tr: Seq<XDrv>, ls: Seq<nat>, de: XDrv, b: nat, r: (u8, u8, u8, u8),
    usi: Seq<(nat, bool)>, ht: int, h: int) -> (f: Option<int>)
    requires
        1 <= h <= ht + 1,
        ht < ls.len(),
        forall|hh: int| 1 <= hh < h ==> #[trigger] cgoodk(tr, ls, de, b, r, usi, hh),
    ensures
        f is None ==> forall|hh: int| 1 <= hh <= ht ==> #[trigger] cgoodk(tr, ls, de, b, r, usi, hh),
        f is Some ==> 1 <= f->Some_0 <= ht && !cgoodk(tr, ls, de, b, r, usi, f->Some_0) && forall|
            hh: int| 1 <= hh < f->Some_0 ==> #[trigger] cgoodk(tr, ls, de, b, r, usi, hh),
    decreases ht + 1 - h,
{
    if h > ht {
        None
    } else if !cgoodk(tr, ls, de, b, r, usi, h) {
        Some(h)
    } else {
        lemma_cbadk(tr, ls, de, b, r, usi, ht, h + 1)
    }
}

/// The head state at a head whose conditions hold passes the head's check and the `usable`
/// clauses and is related to the instance.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cheadk(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, us: spec_fn(nat) -> Seq<(nat, bool)>,
    i: nat, de: XDrv, r: (u8, u8, u8, u8), h: int)
    requires
        cset(ch, evs, tr, codes, m, d0, lx, lp),
        i < lx.len(),
        0 <= h < lx[i as int].len(),
        lx[i as int][h] <= m,
        crel(tree_run(evs.take(lx[i as int][0] as int))->Ok_0, tr[lx[i as int][0] as int], de),
        ckhc(de),
        h == 0 || cgoodk(tr, lx[i as int], de, lx[i as int][0], r, us(i), h),
    ensures
        ({
            let l = lx[i as int][h];
            let hh = cheadk(tr, lx, i, h, de, r);
            &&& khead_result(de.s, hh.s)
            &&& kusable_ok(hh.s, de.s, de.tags, us(i))
            &&& crel(tree_run(evs.take(l as int))->Ok_0, tr[l as int], hh)
            &&& ckhc(hh)
            &&& hh.tags.len() == tr[l as int].tags.len()
            &&& de.tags.len() <= hh.tags.len()
            &&& forall|q: int| 0 <= q < de.tags.len() ==> #[trigger] hh.tags[q] == de.tags[q]
        }),
{
    hide(crel);
    hide(ckhc);
    hide(khead_result);
    hide(klatch);
    hide(cnorevive);
    hide(chead_g);
    hide(kusable_ok);
    hide(cset);
    let ls = lx[i as int];
    let b = ls[0];
    let l = ls[h];
    let usi = us(i);
    let e1 = evs.take(m as int + 1);
    assert(lx_ok(evs, lx, lp) && cloop(evs, ls) && m < evs.len()) by {
        reveal(cset);
    }
    assert(cheads(evs, ls));
    assert(b <= l) by {
        if h > 0 {
            assert(ls[0] < ls[h]);
        }
    }
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, l);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, b);
    lemma_cloop_take(evs, ls, (m + 1) as nat, h);
    assert(e1.take(b as int) =~= evs.take(b as int));
    assert(e1.take(l as int) =~= evs.take(l as int));
    let ab = tree_run(evs.take(b as int))->Ok_0;
    if h == 0 {
        lemma_klatch_rel_refl(ab, tr[b as int], de, r.0, r.1, r.2, r.3);
        lemma_cnorevive_refl(ab, tr, de, b);
        lemma_kusable_rel_refl(ab, tr[b as int], de, usi);
    } else {
        assert(klatch(tr[l as int].s, de.s, r.0, r.1, r.2, r.3) && kusable_ok(tr[l as int].s, de.s,
            de.tags, usi));
    }
    assert(de.tags.len() == tr[b as int].tags.len()) by {
        reveal(crel);
    }
    lemma_chead_rel(ch, e1, tr, codes, b, l, de, r.0, r.1, r.2, r.3);
    lemma_xhold_run(ch, e1, tr, codes, b, l, 0);
    let hh = cheadk(tr, lx, i, h, de, r);
    assert(hh == chead_g(de, tr[l as int], tr[b as int].tags.len() as nat, r.0, r.1, r.2, r.3));
    assert(hh.tags.len() == tr[l as int].tags.len() && de.tags.len() <= hh.tags.len() && forall|q: int|
        0 <= q < de.tags.len() ==> #[trigger] hh.tags[q] == de.tags[q]) by {
        reveal(chead_g);
    }
    // The `usable` clauses: the head's `W` behaves as the instance's.
    let al = tree_run(evs.take(l as int))->Ok_0;
    lemma_crel_get(al, tr[l as int], hh, 0);
    lemma_crel_get(ab, tr[b as int], de, 0);
    assert(hh.s.w.chosen == de.s.w.chosen) by {
        reveal(chead_g);
    }
    if de.s.w.chosen {
        assert(kslot(de.s, 0) == de.s.w && kslot(tr[b as int].s, 0) == tr[b as int].s.w);
        assert(crel_slot(tr[b as int], de, 0));
        let h0 = tr[b as int].hold[0];
        assert(clive(de, h0) && tr[b as int].s.w.chosen);
        assert(tr[l as int].hold[0] == h0);
        assert(hh.tags[h0 as int] == de.tags[h0 as int]);
        assert(crel_slot(tr[l as int], hh, 0));
        assert(kslot(hh.s, 0) == hh.s.w && kslot(tr[l as int].s, 0) == tr[l as int].s.w);
        assert(ksim(tr[l as int].s.w, hh.s.w));
    }
    lemma_kusable_wsim(tr[l as int].s, hh.s, de.s, de.tags, usi);
}


// =============================================================================================
// The base pass's head
// =============================================================================================

/// What the base pass's head needs of a slot: `kraw2` and, filled, the head's consistency.
#[verifier::opaque]
pub open spec fn kid_ok(x: WatchedSlot) -> bool {
    kraw2(x) && (x.chosen ==> khc(x))
}

/// A slot with `kid_ok` is the head slot of its own validity, and passes the head's check.
pub proof fn lemma_khead_id_slot(x: WatchedSlot, common: bool, writers: bool, may: bool, init_ok: bool)
    requires
        kid_ok(x),
    ensures
        khead_slot(x, common, writers, may, init_ok, x.valid, false, false, false, false) == x,
        khead_ok(x, x),
{
    reveal(kid_ok);
}

/// The slots of a state with the head's consistency.
pub proof fn lemma_ckhc_slots(de: XDrv)
    requires
        ckhc(de),
    ensures
        kid_ok(de.s.w) && kid_ok(de.s.t) && kid_ok(de.s.e1),
        kid_ok(de.s.e2) && kid_ok(de.s.e3) && kid_ok(de.s.e4),
{
    reveal(kid_ok);
    let e = de.s;
    assert(kslot(e, 0) == e.w && kslot(e, 1) == e.t && kslot(e, 2) == e.e1 && kslot(e, 3) == e.e2
        && kslot(e, 4) == e.e3 && kslot(e, 5) == e.e4);
}

/// A state whose slots have `kid_ok` is the head state of its own valid slots, and passes the
/// head's check.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_khead_id(e: KState, common: u8, writers: u8, may: u8, inits: u8)
    requires
        kid_ok(e.w) && kid_ok(e.t) && kid_ok(e.e1),
        kid_ok(e.e2) && kid_ok(e.e3) && kid_ok(e.e4),
    ensures
        khead(e, common, writers, may, inits, kvalid(e), 0u8, 0u8, 0u8, 0u8, false) == e,
        khead_result(e, e),
{
    hide(khead_slot);
    hide(khead_ok);
    lemma_m6_bit6(e.w.valid, e.t.valid, e.e1.valid, e.e2.valid, e.e3.valid, e.e4.valid);
    assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8 && 0u8 & 4u8 == 0u8 && 0u8 & 8u8 == 0u8 && 0u8
        & 16u8 == 0u8 && 0u8 & 32u8 == 0u8) by (bit_vector);
    lemma_khead_id_slot(e.w, common & 1 != 0, writers & 1 != 0, may & 1 != 0, inits & 1 != 0);
    lemma_khead_id_slot(e.t, common & 2 != 0, writers & 2 != 0, may & 2 != 0, inits & 2 != 0);
    lemma_khead_id_slot(e.e1, common & 4 != 0, writers & 4 != 0, may & 4 != 0, inits & 4 != 0);
    lemma_khead_id_slot(e.e2, common & 8 != 0, writers & 8 != 0, may & 8 != 0, inits & 8 != 0);
    lemma_khead_id_slot(e.e3, common & 16 != 0, writers & 16 != 0, may & 16 != 0, inits & 16 != 0);
    lemma_khead_id_slot(e.e4, common & 32 != 0, writers & 32 != 0, may & 32 != 0, inits & 32 != 0);
}

/// The base pass's head: a state of the check with the head's consistency is the head state of
/// its own valid slots, and passes the head's check and the `usable` clauses.
pub proof fn lemma_cbasek(de: XDrv, usi: Seq<(nat, bool)>, r: (u8, u8, u8, u8))
    requires
        ckhc(de),
    ensures
        cbasek_ok(de, usi, r),
{
    lemma_ckhc_slots(de);
    lemma_khead_id(de.s, r.0, r.1, r.2, r.3);
    lemma_kusable_refl(de.s, de.tags, usi);
}

// =============================================================================================
// The roots the head and the latch read
// =============================================================================================

/// The roots `a` and `b` have the same bit for every slot filled in the snapshot `e`.
pub open spec fn kroots_agree(e: KState, a: u8, b: u8) -> bool {
    &&& e.w.chosen ==> (a & 1 != 0) == (b & 1 != 0)
    &&& e.t.chosen ==> (a & 2 != 0) == (b & 2 != 0)
    &&& e.e1.chosen ==> (a & 4 != 0) == (b & 4 != 0)
    &&& e.e2.chosen ==> (a & 8 != 0) == (b & 8 != 0)
    &&& e.e3.chosen ==> (a & 16 != 0) == (b & 16 != 0)
    &&& e.e4.chosen ==> (a & 32 != 0) == (b & 32 != 0)
}

/// The head of a slot free in the snapshot does not read the slot's bits of the roots.
pub proof fn lemma_khead_slot_roots(x: WatchedSlot, c1: bool, w1: bool, m1: bool, i1: bool, c2: bool,
    w2: bool, m2: bool, i2: bool, vv: bool, va: bool, vf: bool, vc: bool, vi: bool)
    requires
        x.chosen ==> c1 == c2 && w1 == w2 && m1 == m2 && i1 == i2,
    ensures
        khead_slot(x, c1, w1, m1, i1, vv, va, vf, vc, vi) == khead_slot(x, c2, w2, m2, i2, vv, va, vf, vc,
            vi),
{
}

/// The head reads the roots only at the slots filled in the snapshot: two roots that agree there
/// give the same head state for the same choices.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_khead_roots(e: KState, r: (u8, u8, u8, u8), q: (u8, u8, u8, u8), vv: u8, va: u8,
    vf: u8, vc: u8, vi: u8, vu: bool)
    requires
        kroots_agree(e, r.0, q.0),
        kroots_agree(e, r.1, q.1),
        kroots_agree(e, r.2, q.2),
        kroots_agree(e, r.3, q.3),
    ensures
        khead(e, r.0, r.1, r.2, r.3, vv, va, vf, vc, vi, vu) == khead(e, q.0, q.1, q.2, q.3, vv, va, vf, vc,
            vi, vu),
{
    hide(khead_slot);
    lemma_khead_slot_roots(e.w, r.0 & 1 != 0, r.1 & 1 != 0, r.2 & 1 != 0, r.3 & 1 != 0, q.0 & 1 != 0, q.1 & 1
        != 0, q.2 & 1 != 0, q.3 & 1 != 0, vv & 1 != 0, va & 1 != 0, vf & 1 != 0, vc & 1 != 0, vi & 1 != 0);
    lemma_khead_slot_roots(e.t, r.0 & 2 != 0, r.1 & 2 != 0, r.2 & 2 != 0, r.3 & 2 != 0, q.0 & 2 != 0, q.1 & 2
        != 0, q.2 & 2 != 0, q.3 & 2 != 0, vv & 2 != 0, va & 2 != 0, vf & 2 != 0, vc & 2 != 0, vi & 2 != 0);
    lemma_khead_slot_roots(e.e1, r.0 & 4 != 0, r.1 & 4 != 0, r.2 & 4 != 0, r.3 & 4 != 0, q.0 & 4 != 0, q.1 & 4
        != 0, q.2 & 4 != 0, q.3 & 4 != 0, vv & 4 != 0, va & 4 != 0, vf & 4 != 0, vc & 4 != 0, vi & 4 != 0);
    lemma_khead_slot_roots(e.e2, r.0 & 8 != 0, r.1 & 8 != 0, r.2 & 8 != 0, r.3 & 8 != 0, q.0 & 8 != 0, q.1 & 8
        != 0, q.2 & 8 != 0, q.3 & 8 != 0, vv & 8 != 0, va & 8 != 0, vf & 8 != 0, vc & 8 != 0, vi & 8 != 0);
    lemma_khead_slot_roots(e.e3, r.0 & 16 != 0, r.1 & 16 != 0, r.2 & 16 != 0, r.3 & 16 != 0, q.0 & 16 != 0, q.1
        & 16 != 0, q.2 & 16 != 0, q.3 & 16 != 0, vv & 16 != 0, va & 16 != 0, vf & 16 != 0, vc & 16 != 0, vi & 16
        != 0);
    lemma_khead_slot_roots(e.e4, r.0 & 32 != 0, r.1 & 32 != 0, r.2 & 32 != 0, r.3 & 32 != 0, q.0 & 32 != 0, q.1
        & 32 != 0, q.2 & 32 != 0, q.3 & 32 != 0, vv & 32 != 0, va & 32 != 0, vf & 32 != 0, vc & 32 != 0, vi & 32
        != 0);
}

/// The latch check (with the `usable` clauses) reads the roots only at the slots filled in the
/// snapshot.
pub proof fn lemma_klatch_roots(s: KState, e: KState, tags: Seq<u8>, usi: Seq<(nat, bool)>,
    r: (u8, u8, u8, u8), q: (u8, u8, u8, u8))
    requires
        kroots_agree(e, r.0, q.0),
        kroots_agree(e, r.1, q.1),
        kroots_agree(e, r.2, q.2),
        kroots_agree(e, r.3, q.3),
    ensures
        klatch_u(s, e, tags, usi, r.0, r.1, r.2, r.3) == klatch_u(s, e, tags, usi, q.0, q.1, q.2, q.3),
{
}

// =============================================================================================
// The case analysis
// =============================================================================================

/// The facts at a loop execution's entry, on a path that reached it related to the instance.
pub open spec fn cloopfk(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    chk: spec_fn(nat) -> u8, c: CCtx6, i: nat, p: nat, d: XDrv, g: CGoal, de: XDrv) -> bool {
    let b = lx[i as int][0];
    &&& cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g)
    &&& i < lx.len()
    &&& cink(lp, i as int, c)
    &&& p <= b <= g.pos
    &&& crel(tree_run(evs.take(b as int))->Ok_0, tr[b as int], de)
    &&& ckhc(de)
    &&& d.tags.len() <= de.tags.len()
    &&& forall|q: int| 0 <= q < d.tags.len() ==> #[trigger] de.tags[q] == d.tags[q]
}

/// Into the iteration of the head `h` that holds the goal: the path there keeps the goal.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_cinv_iterk(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    chk: spec_fn(nat) -> u8, c: CCtx6, i: nat, p: nat, d: XDrv, g: CGoal, de: XDrv, h: int)
    requires
        cloopfk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g, de),
        0 <= h,
        h + 1 < lx[i as int].len(),
        lx[i as int][h] <= g.pos < lx[i as int][h + 1],
        h == 0 || cgoodk(tr, lx[i as int], de, lx[i as int][0], rts(i, de), us(i), h),
    ensures
        ({
            let hh = cheadk(tr, lx, i, h, de, rts(i, de));
            &&& khead_result(de.s, hh.s)
            &&& kusable_ok(hh.s, de.s, de.tags, us(i))
            &&& cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, CCtx6 {
                id: i as int,
                it: h,
                snap: de,
            }, (i + 1) as nat, lx[i as int][h], hh, g)
        }),
{
    hide(crel);
    hide(ckhc);
    hide(cset);
    hide(cagree);
    hide(khead_result);
    hide(klatch);
    hide(cheadk);
    hide(kusable_ok);
    hide(klatch_u);
    let ls = lx[i as int];
    let r = rts(i, de);
    let l = ls[h];
    let hh = cheadk(tr, lx, i, h, de, r);
    let c2 = CCtx6 { id: i as int, it: h, snap: de };
    assert(cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g));
    assert(cset(ch, evs, tr, codes, m, d0, lx, lp));
    assert(lx_ok(evs, lx, lp)) by {
        reveal(cset);
    }
    assert(cheads(evs, ls));
    assert(l <= m);
    lemma_cheadk(ch, evs, tr, codes, m, d0, lx, lp, us, i, de, r, h);
    assert(g.kind != 1u8 && g.kind != 3u8) by {
        if g.kind == 1u8 || g.kind == 3u8 {
            let e = cendk(evs, lx, c);
            assert(g.pos == e);
            assert(ls[ls.len() - 1] <= e) by {
                if c.id >= 0 {
                    assert(lp[i as int].0 >= 0);
                }
            }
            assert(ls[h + 1] <= ls[ls.len() - 1]) by {
                if h + 1 < ls.len() - 1 {
                    assert(ls[h + 1] < ls[ls.len() - 1]);
                }
            }
        }
    }
    assert(p <= l) by {
        assert(lx[i as int][0] <= l) by {
            if h > 0 {
                assert(ls[0] < ls[h]);
            }
        }
    }
    assert(d.tags.len() <= hh.tags.len());
    assert forall|q: int| 0 <= q < d.tags.len() implies #[trigger] hh.tags[q] == d.tags[q] by {
        assert(de.tags[q] == d.tags[q]);
    }
    lemma_cgoal_carry(ch, evs, tr, codes, m, d0, lx, lp, c.snap.s, p, d, l, hh, g);
    assert forall|i2: int|
        (i + 1) as nat <= i2 < lx.len() && #[trigger] cink(lp, i2, c2) implies l <= lx[i2][0] by {
        assert(lp[i2].0 == i as int && lp[i2].1 == h);
    }
    assert(g.pos < cendk(evs, lx, c2));
}

/// Out of the loop execution at its last head: the path keeps the goal in the same context.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_cinv_exitk(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    chk: spec_fn(nat) -> u8, c: CCtx6, i: nat, p: nat, d: XDrv, g: CGoal, de: XDrv)
    requires
        cloopfk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g, de),
        lx[i as int][lx[i as int].len() - 1] <= g.pos,
        lx[i as int].len() == 1 || cgoodk(tr, lx[i as int], de, lx[i as int][0], rts(i, de), us(i),
            lx[i as int].len() - 1),
    ensures
        ({
            let hh = cheadk(tr, lx, i, lx[i as int].len() - 1, de, rts(i, de));
            &&& khead_result(de.s, hh.s)
            &&& kusable_ok(hh.s, de.s, de.tags, us(i))
            &&& cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, (i + 1) as nat, lx[
                i as int][lx[i as int].len() - 1], hh, g)
        }),
{
    hide(crel);
    hide(ckhc);
    hide(cset);
    hide(cagree);
    hide(khead_result);
    hide(klatch);
    hide(cheadk);
    hide(kusable_ok);
    hide(klatch_u);
    let ls = lx[i as int];
    let r = rts(i, de);
    let h = ls.len() - 1;
    let l = ls[h];
    let hh = cheadk(tr, lx, i, h, de, r);
    assert(cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g));
    assert(cset(ch, evs, tr, codes, m, d0, lx, lp));
    assert(lx_ok(evs, lx, lp)) by {
        reveal(cset);
    }
    assert(cheads(evs, ls));
    assert(0 <= h);
    assert(l <= m);
    lemma_cheadk(ch, evs, tr, codes, m, d0, lx, lp, us, i, de, r, h);
    assert(p <= l) by {
        assert(lx[i as int][0] <= l) by {
            if h > 0 {
                assert(ls[0] < ls[h]);
            }
        }
    }
    assert(l <= cendk(evs, lx, c)) by {
        if c.id >= 0 {
            assert(lp[i as int].0 >= 0);
        }
    }
    assert(d.tags.len() <= hh.tags.len());
    assert forall|q: int| 0 <= q < d.tags.len() implies #[trigger] hh.tags[q] == d.tags[q] by {
        assert(de.tags[q] == d.tags[q]);
    }
    lemma_cgoal_carry(ch, evs, tr, codes, m, d0, lx, lp, c.snap.s, p, d, l, hh, g);
    assert forall|i2: int|
        (i + 1) as nat <= i2 < lx.len() && #[trigger] cink(lp, i2, c) implies l <= lx[i2][0] by {
        assert(cink(lp, i as int, c));
        assert(lp[i as int] == lp[i2]);
    }
}

/// Into the iteration before the first failing latch check: the path's goal becomes that latch.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_cinv_latchk(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    chk: spec_fn(nat) -> u8, c: CCtx6, i: nat, p: nat, d: XDrv, g: CGoal, de: XDrv, f: int)
    requires
        cloopfk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g, de),
        1 <= f < lx[i as int].len(),
        lx[i as int][f] <= g.pos,
        f - 1 == 0 || cgoodk(tr, lx[i as int], de, lx[i as int][0], rts(i, de), us(i), f - 1),
        !klatch_u(tr[lx[i as int][f] as int].s, de.s, de.tags, us(i), rts(i, de).0, rts(i, de).1,
            rts(i, de).2, rts(i, de).3),
    ensures
        ({
            let hh = cheadk(tr, lx, i, f - 1, de, rts(i, de));
            &&& khead_result(de.s, hh.s)
            &&& kusable_ok(hh.s, de.s, de.tags, us(i))
            &&& cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, CCtx6 {
                id: i as int,
                it: f - 1,
                snap: de,
            }, (i + 1) as nat, lx[i as int][f - 1], hh, CGoal { kind: 1u8, pos: lx[i as int][f], t: 0 })
        }),
{
    hide(crel);
    hide(ckhc);
    hide(cset);
    hide(cagree);
    hide(khead_result);
    hide(klatch);
    hide(cheadk);
    hide(kusable_ok);
    hide(klatch_u);
    let ls = lx[i as int];
    let r = rts(i, de);
    let h = f - 1;
    let l = ls[h];
    let hh = cheadk(tr, lx, i, h, de, r);
    let c2 = CCtx6 { id: i as int, it: h, snap: de };
    let b = ls[0];
    assert(cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g));
    assert(cset(ch, evs, tr, codes, m, d0, lx, lp));
    assert(lx_ok(evs, lx, lp) && m < evs.len()) by {
        reveal(cset);
    }
    assert(cheads(evs, ls));
    assert(ls[h] < ls[f]);
    assert(l <= m);
    lemma_cheadk(ch, evs, tr, codes, m, d0, lx, lp, us, i, de, r, h);
    assert(b <= l) by {
        if h > 0 {
            assert(ls[0] < ls[h]);
        }
    }
    let e1 = evs.take(m as int + 1);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, l);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, b);
    lemma_crel_get(tree_run(evs.take(b as int))->Ok_0, tr[b as int], de, 0);
    assert forall|j: int|
        0 <= j < 6 && #[trigger] kslot(de.s, j).chosen implies j < 2 && kslot(tr[l as int].s,
        j).chosen && clive(hh, tr[l as int].hold[j]) by {
        if j >= 2 {
            lemma_crel_efree(tree_run(evs.take(b as int))->Ok_0, tr[b as int], de, j);
        }
        assert(crel_slot(tr[b as int], de, j));
        lemma_xhold_run(ch, e1, tr, codes, b, l, j);
        let h0 = tr[b as int].hold[j];
        assert(clive(de, h0));
        assert(hh.tags[h0 as int] == de.tags[h0 as int]);
    }
    assert forall|i2: int|
        (i + 1) as nat <= i2 < lx.len() && #[trigger] cink(lp, i2, c2) implies l <= lx[i2][0] by {
        assert(lp[i2].0 == i as int && lp[i2].1 == h);
    }
    assert(cendk(evs, lx, c2) == ls[f]);
    assert(p <= l);
}

/// Into the iteration before the first head where a slot dead at the entry has come back: the
/// path's goal becomes the first initialization of that slot's tag, which it does not know.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_cinv_revivek(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    chk: spec_fn(nat) -> u8, c: CCtx6, i: nat, p: nat, d: XDrv, g: CGoal, de: XDrv, f: int)
    -> (rv: (nat, nat))
    requires
        cloopfk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g, de),
        1 <= f < lx[i as int].len(),
        lx[i as int][f] <= g.pos,
        f - 1 == 0 || cgoodk(tr, lx[i as int], de, lx[i as int][0], rts(i, de), us(i), f - 1),
        !cnorevive(tr, de, lx[i as int][0], lx[i as int][f]),
    ensures
        ({
            let hh = cheadk(tr, lx, i, f - 1, de, rts(i, de));
            &&& khead_result(de.s, hh.s)
            &&& kusable_ok(hh.s, de.s, de.tags, us(i))
            &&& cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, CCtx6 {
                id: i as int,
                it: f - 1,
                snap: de,
            }, (i + 1) as nat, lx[i as int][f - 1], hh, CGoal { kind: 2u8, pos: rv.1, t: rv.0 })
        }),
{
    hide(crel);
    hide(ckhc);
    hide(cset);
    hide(cagree);
    hide(khead_result);
    hide(klatch);
    hide(cheadk);
    hide(kusable_ok);
    hide(klatch_u);
    let ls = lx[i as int];
    let r = rts(i, de);
    let h = f - 1;
    let l = ls[h];
    let lf = ls[f];
    let hh = cheadk(tr, lx, i, h, de, r);
    let c2 = CCtx6 { id: i as int, it: h, snap: de };
    let b = ls[0];
    assert(cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g));
    assert(cset(ch, evs, tr, codes, m, d0, lx, lp));
    assert(lx_ok(evs, lx, lp) && m < evs.len() && no_int(evs) && a5_frames(evs)) by {
        reveal(cset);
    }
    assert(cheads(evs, ls));
    assert(ls[h] < ls[f]);
    assert(l <= m);
    lemma_cheadk(ch, evs, tr, codes, m, d0, lx, lp, us, i, de, r, h);
    assert(b <= l) by {
        if h > 0 {
            assert(ls[0] < ls[h]);
        }
    }
    let e1 = evs.take(m as int + 1);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, lf);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, l);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, b);
    let ab = tree_run(evs.take(b as int))->Ok_0;
    lemma_crel_get(ab, tr[b as int], de, 0);
    // The slot that came back, and its tag.
    if h == 0 {
        lemma_cnorevive_refl(ab, tr, de, b);
    }
    assert(cnorevive(tr, de, b, l));
    let j = choose|j: int|
        0 <= j < 2 && #[trigger] kslot(tr[b as int].s, j).chosen && !kslot(de.s, j).chosen && !(
        !kslot(tr[lf as int].s, j).protected || !kslot(tr[lf as int].s, j).initialized);
    let t = tr[b as int].hold[j];
    lemma_xhold_run(ch, e1, tr, codes, b, l, j);
    lemma_xhold_run(ch, e1, tr, codes, b, lf, j);
    assert(tr[l as int].hold[j] == t && tr[lf as int].hold[j] == t);
    assert(!kslot(tr[l as int].s, j).protected || !kslot(tr[l as int].s, j).initialized);
    lemma_slot_pi(ch, e1, tr, codes, lf, j);
    lemma_slot_pi(ch, e1, tr, codes, l, j);
    assert(e1.take(l as int) =~= evs.take(l as int));
    assert(e1.take(lf as int) =~= evs.take(lf as int));
    let al = tree_run(evs.take(l as int))->Ok_0;
    let af = tree_run(evs.take(lf as int))->Ok_0;
    assert(af.nodes[t].protected && af.nodes[t].initialized);
    assert(tree_ok(evs.take(lf as int))) by {
        lemma_tree_take_ok(evs, lf as int, m as int);
    }
    if !al.nodes[t].protected {
        lemma_stays_unprotected(evs, l as int, lf as int, t);
    }
    assert(!al.nodes[t].initialized);
    let pos = lemma_first_init_at(evs, l as int, lf as int, t);
    // The tag is unknown to the path.
    assert(crel_slot(tr[b as int], de, j));
    assert(!clive(de, t)) by {
        reveal(crel);
    }
    assert(t < de.tags.len()) by {
        reveal(crel);
        lemma_cctx_run(ch, e1, tr, codes, b);
        lemma_cctx_get(ab, tr[b as int]);
    }
    assert(hh.tags[t as int] == de.tags[t as int]);
    assert forall|i2: int|
        (i + 1) as nat <= i2 < lx.len() && #[trigger] cink(lp, i2, c2) implies l <= lx[i2][0] by {
        assert(lp[i2].0 == i as int && lp[i2].1 == h);
    }
    assert(cendk(evs, lx, c2) == ls[f]);
    assert(p <= l);
    (t, pos as nat)
}

/// The base pass of a loop execution: from the snapshot itself, the first iteration, whose end
/// is its goal (kind 3).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cinv_basek(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    chk: spec_fn(nat) -> u8, c: CCtx6, i: nat, p: nat, d: XDrv, g: CGoal, de: XDrv)
    requires
        cloopfk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g, de),
        lx[i as int].len() >= 2,
        lx[i as int][1] <= g.pos,
    ensures
        cbasek_ok(de, us(i), rts(i, de)),
        cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, CCtx6 { id: i as int, it: 0, snap: de },
            (i + 1) as nat, lx[i as int][0], de, CGoal { kind: 3u8, pos: lx[i as int][1], t: 0 }),
{
    hide(crel);
    hide(ckhc);
    hide(cset);
    hide(cagree);
    hide(cbasek_ok);
    let ls = lx[i as int];
    let b = ls[0];
    let cb = CCtx6 { id: i as int, it: 0, snap: de };
    assert(cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g));
    assert(lx_ok(evs, lx, lp)) by {
        reveal(cset);
    }
    assert(cheads(evs, ls));
    assert(ls[0] < ls[1]);
    lemma_cbasek(de, us(i), rts(i, de));
    assert(cendk(evs, lx, cb) == ls[1]);
    assert forall|i2: int|
        (i + 1) as nat <= i2 < lx.len() && #[trigger] cink(lp, i2, cb) implies b <= lx[i2][0] by {
        assert(lp[i2].0 == i as int && lp[i2].1 == 0);
    }
}

/// The case analysis: a path related to the instance, with a goal it can reach, has a plan with
/// which it reports, or, for the end of a base pass, reports or passes its latch check.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cmaink(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, c: CCtx6, i: nat, p: nat, d: XDrv,
    g: CGoal) -> (plan: spec_fn(nat) -> int)
    requires
        cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g),
    ensures
        cfromk(evs, tr, lx, lp, rts, us, rho, chk, plan, c, i, p, d, true) || (g.kind == 3u8
            && cfromk(evs, tr, lx, lp, rts, us, rho, chk, plan, c, i, p, d, false)),
    decreases lx.len() - i, 2nat,
{
    hide(cinvk);
    hide(cst);
    hide(ccode);
    hide(klatch_u);
    hide(cset);
    if i >= lx.len() {
        let e = cendk(evs, lx, c);
        let r = rts(c.id as nat, c.snap);
        assert(csetk(ch, evs, tr, codes, m, d0, lx, lp, us) && cagree(ch, chk, evs.take(m as int
            + 1), tr, 0, m as int) && p <= g.pos <= m && crel(tree_run(evs.take(p as int))->Ok_0,
            tr[p as int], d) && ckhc(d) && g.kind <= 3u8) by {
            reveal(cinvk);
        }
        let e1 = evs.take(m as int + 1);
        if g.kind == 0u8 {
            assert(g.pos == m && g.pos < e) by {
                reveal(cinvk);
            }
            lemma_cagree_sub(ch, chk, e1, tr, 0, m as int, p as int, m as int);
            lemma_creport_x(ch, evs, tr, codes, m, d0, lx, lp, rho, chk, p, d);
            let q = choose|q: nat| p <= q < m + 1 && #[trigger] ccode(chk, evs, rho, p, q, d)
                != WATCHED_OK;
            assert(p <= q < e);
        } else if g.kind == 2u8 {
            let a = tree_run(evs.take(p as int))->Ok_0;
            assert(g.pos < m && g.pos < e && g.t < d.tags.len() && d.tags[g.t as int]
                == WATCHED_UNKNOWN_TAG && g.t < a.count && !a.nodes[g.t].cell && !tree_run(
                evs.take(g.pos as int))->Ok_0.nodes[g.t].initialized && tree_run(evs.take(
                g.pos as int + 1))->Ok_0.nodes[g.t].initialized) by {
                reveal(cinvk);
            }
            assert(m < evs.len() && no_int(evs)) by {
                reveal(cset);
            }
            lemma_cagree_sub(ch, chk, e1, tr, 0, m as int, p as int, g.pos as int + 1);
            assert(tree_ok(evs.take(g.pos as int + 1))) by {
                reveal(cset);
                lemma_tree_take_ok(evs, g.pos as int + 1, m as int);
            }
            if a.nodes[g.t].initialized {
                lemma_tree_take_ok(evs, g.pos as int, g.pos as int + 1);
                lemma_init_run(evs, p as int, g.pos as int, g.t);
            }
            lemma_crevive_x(ch, evs, tr, codes, m, d0, lx, lp, rho, chk, p, d, g.t, g.pos);
            let q = choose|q: nat| p <= q < g.pos + 1 && #[trigger] ccode(chk, evs, rho, p, q, d)
                != WATCHED_OK;
            assert(p <= q < e);
        } else if g.kind == 1u8 {
            assert(g.pos == e && c.id >= 0 && !klatch_u(tr[g.pos as int].s, c.snap.s, c.snap.tags,
                us(c.id as nat), r.0, r.1, r.2, r.3) && forall|j: int|
                0 <= j < 6 && #[trigger] kslot(c.snap.s, j).chosen ==> j < 2 && kslot(
                    tr[p as int].s, j).chosen && clive(d, tr[p as int].hold[j])) by {
                reveal(cinvk);
            }
            lemma_cagree_sub(ch, chk, e1, tr, 0, m as int, p as int, g.pos as int);
            lemma_clatch_xu(ch, evs, tr, codes, m, d0, lx, lp, rho, chk, p, d, g.pos, c.snap, us(
                c.id as nat), r);
        } else {
            assert(c.id >= 0) by {
                reveal(cinvk);
            }
        }
        |x: nat| 0int
    } else if !cink(lp, i as int, c) {
        assert(cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, (i + 1) as nat, p, d, g))
            by {
            reveal(cinvk);
        }
        lemma_cmaink(ch, evs, tr, codes, m, d0, lx, lp, rts, us, rho, chk, c, (i + 1) as nat, p, d, g)
    } else {
        lemma_cloopk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, rho, chk, c, i, p, d, g)
    }
}

/// The case analysis at loop execution `i`.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub proof fn lemma_cloopk(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, c: CCtx6, i: nat, p: nat, d: XDrv,
    g: CGoal) -> (plan: spec_fn(nat) -> int)
    requires
        cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g),
        i < lx.len(),
        cink(lp, i as int, c),
    ensures
        cfromk(evs, tr, lx, lp, rts, us, rho, chk, plan, c, i, p, d, true) || (g.kind == 3u8
            && cfromk(evs, tr, lx, lp, rts, us, rho, chk, plan, c, i, p, d, false)),
    decreases lx.len() - i, 1nat,
{
    hide(cinvk);
    hide(cst);
    hide(ccode);
    hide(klatch);
    hide(klatch_u);
    hide(cnorevive);
    hide(cgoodk);
    hide(cheadk);
    hide(khead_result);
    hide(kusable_ok);
    hide(cloopfk);
    hide(crel);
    hide(ckhc);
    hide(cset);
    hide(csetk);
    hide(cagree);
    hide(cbasek_ok);
    let ls = lx[i as int];
    let b = ls[0];
    let n = ls.len();
    let e = cendk(evs, lx, c);
    assert(csetk(ch, evs, tr, codes, m, d0, lx, lp, us) && p <= b && p <= g.pos && g.pos <= m
        && (g.kind == 1u8 || g.kind == 3u8 ==> g.pos == e) && (c.id >= 0 ==> c.id < i)
        && g.kind <= 3u8) by {
        reveal(cinvk);
    }
    assert(cset(ch, evs, tr, codes, m, d0, lx, lp)) by {
        reveal(csetk);
    }
    assert(lx_ok(evs, lx, lp)) by {
        reveal(cset);
    }
    assert(cheads(evs, ls));
    assert(ls[n - 1] <= e) by {
        if c.id >= 0 {
            assert(lp[i as int].0 >= 0);
        }
    }
    assert(b <= ls[n - 1]) by {
        if n > 1 {
            assert(ls[0] < ls[n - 1]);
        }
    }
    if g.pos < b {
        assert(g.kind == 0u8 || g.kind == 2u8);
        let pl = lemma_cmaink_end_early(ch, evs, tr, codes, m, d0, lx, lp, rts, us, rho, chk, c, i, p,
            d, g);
        assert(crep(chk, evs, rho, p, b, d));
        return |x: nat| 0int;
    }
    if crep(chk, evs, rho, p, b, d) {
        return |x: nat| 0int;
    }
    assert forall|q: nat| p <= q < b implies #[trigger] ccode(chk, evs, rho, p, q, d)
        == WATCHED_OK by {}
    let e1 = evs.take(m as int + 1);
    assert(cagree(ch, chk, e1, tr, 0, m as int) && crel(tree_run(evs.take(p as int))->Ok_0,
        tr[p as int], d) && ckhc(d)) by {
        reveal(cinvk);
    }
    lemma_cagree_sub(ch, chk, e1, tr, 0, m as int, p as int, b as int);
    lemma_cseg_x(ch, evs, tr, codes, m, d0, lx, lp, rho, chk, p, b, d);
    let de = cst(chk, evs, rho, p, b, d);
    let r = rts(i, de);
    let usi = us(i);
    assert(cloopfk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g, de)) by {
        reveal(cloopfk);
    }
    let ht = lemma_cfind_seg(ls, g.pos, 0);
    let fo = lemma_cbadk(tr, ls, de, b, r, usi, ht, 1);
    let cb = CCtx6 { id: i as int, it: 0, snap: de };
    let h: int = match fo {
        None => ht,
        Some(f) => f - 1,
    };
    let hh = cheadk(tr, lx, i, h, de, r);
    let c2 = if h + 1 < n {
        CCtx6 { id: i as int, it: h, snap: de }
    } else {
        c
    };
    // The continuation from the head `h`, and its goal.
    let g2: CGoal;
    match fo {
        None => {
            g2 = g;
            if ht + 1 < n {
                lemma_cinv_iterk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g, de,
                    ht);
            } else {
                assert(ht == n - 1);
                lemma_cinv_exitk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g, de);
            }
        },
        Some(f) => {
            assert(ls[f] <= g.pos) by {
                if f < ht {
                    assert(ls[f] < ls[ht]);
                }
            }
            assert(f - 1 == 0 || cgoodk(tr, ls, de, b, r, usi, f - 1));
            if !klatch_u(tr[ls[f] as int].s, de.s, de.tags, usi, r.0, r.1, r.2, r.3) {
                g2 = CGoal { kind: 1u8, pos: ls[f], t: 0 };
                lemma_cinv_latchk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g, de,
                    f);
            } else {
                assert(!cnorevive(tr, de, b, ls[f])) by {
                    reveal(cgoodk);
                }
                let tp = lemma_cinv_revivek(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p,
                    d, g, de, f);
                g2 = CGoal { kind: 2u8, pos: tp.1, t: tp.0 };
            }
        },
    }
    assert(khead_result(de.s, hh.s) && kusable_ok(hh.s, de.s, de.tags, usi) && cinvk(ch, evs, tr,
        codes, m, d0, lx, lp, rts, us, chk, c2, (i + 1) as nat, ls[h], hh, g2));
    assert(g.kind != 3u8 ==> g2.kind != 3u8);
    let sub = lemma_cmaink(ch, evs, tr, codes, m, d0, lx, lp, rts, us, rho, chk, c2, (i + 1) as nat,
        ls[h], hh, g2);
    // The base pass, for a later head.
    let pb: spec_fn(nat) -> int = if h >= 1 {
        assert(ls[1] <= g.pos) by {
            if 1 < h {
                assert(ls[1] < ls[h]);
            }
        }
        lemma_cinv_basek(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g, de);
        lemma_cmaink(ch, evs, tr, codes, m, d0, lx, lp, rts, us, rho, chk, cb, (i + 1) as nat, b, de,
            CGoal { kind: 3u8, pos: ls[1], t: 0 })
    } else {
        |x: nat| 0int
    };
    let plan = |x: nat|
        if x == i {
            h
        } else if h >= 1 && cvx(lp, x, cb, (i + 1) as nat) {
            pb(x)
        } else {
            sub(x)
        };
    // The plan agrees with each part's plan where that part's path goes.
    if h >= 1 {
        assert forall|x: nat| #[trigger] cvx(lp, x, cb, (i + 1) as nat) implies plan(x) == pb(x) by {
            lemma_cvx_ge(lp, x, cb, (i + 1) as nat);
        }
        lemma_cfromk_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, pb, cb, (i + 1) as nat, b, de,
            true);
        lemma_cfromk_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, pb, cb, (i + 1) as nat, b, de,
            false);
    }
    assert forall|x: nat| #[trigger] cvx(lp, x, c2, (i + 1) as nat) implies plan(x) == sub(x) by {
        lemma_cvx_ge(lp, x, c2, (i + 1) as nat);
        if h >= 1 && cvx(lp, x, cb, (i + 1) as nat) {
            if h + 1 < n {
                lemma_cvx_disj_iter(lp, x, i, 0, h, de, de);
            } else {
                lemma_cvx_disj_exit(lp, x, i, 0, de, c);
            }
        }
    }
    lemma_cfromk_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, sub, c2, (i + 1) as nat, ls[h], hh,
        true);
    lemma_cfromk_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, sub, c2, (i + 1) as nat, ls[h], hh,
        false);
    assert(plan(i) == h);
    assert(0 <= h < n);
    assert(g.kind == 3u8 && fo is None ==> h + 1 == n);
    plan
}

/// A path whose goal (an event) is before the next loop execution's entry reports there.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cmaink_end_early(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, c: CCtx6, i: nat, p: nat, d: XDrv,
    g: CGoal) -> (u: ())
    requires
        cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, i, p, d, g),
        g.kind == 0u8 || g.kind == 2u8,
    ensures
        crep(chk, evs, rho, p, g.pos + 1, d),
{
    hide(cinvk);
    hide(cst);
    hide(ccode);
    hide(cset);
    assert(csetk(ch, evs, tr, codes, m, d0, lx, lp, us) && cagree(ch, chk, evs.take(m as int + 1),
        tr, 0, m as int) && p <= g.pos <= m && crel(tree_run(evs.take(p as int))->Ok_0, tr[p as int],
        d)) by {
        reveal(cinvk);
    }
    let e1 = evs.take(m as int + 1);
    if g.kind == 0u8 {
        assert(g.pos == m) by {
            reveal(cinvk);
        }
        lemma_cagree_sub(ch, chk, e1, tr, 0, m as int, p as int, m as int);
        lemma_creport_x(ch, evs, tr, codes, m, d0, lx, lp, rho, chk, p, d);
    } else {
        let a = tree_run(evs.take(p as int))->Ok_0;
        assert(g.pos < m && g.t < d.tags.len() && d.tags[g.t as int] == WATCHED_UNKNOWN_TAG && g.t
            < a.count && !a.nodes[g.t].cell && !tree_run(evs.take(g.pos as int))->Ok_0.nodes[g.t].initialized
            && tree_run(evs.take(g.pos as int + 1))->Ok_0.nodes[g.t].initialized) by {
            reveal(cinvk);
        }
        assert(m < evs.len() && no_int(evs)) by {
            reveal(cset);
        }
        lemma_cagree_sub(ch, chk, e1, tr, 0, m as int, p as int, g.pos as int + 1);
        assert(tree_ok(evs.take(g.pos as int + 1))) by {
            reveal(cset);
            lemma_tree_take_ok(evs, g.pos as int + 1, m as int);
        }
        if a.nodes[g.t].initialized {
            lemma_tree_take_ok(evs, g.pos as int, g.pos as int + 1);
            lemma_init_run(evs, p as int, g.pos as int, g.t);
        }
        lemma_crevive_x(ch, evs, tr, codes, m, d0, lx, lp, rho, chk, p, d, g.t, g.pos);
    }
}

// =============================================================================================
// Theorem 28
// =============================================================================================

/// The whole run as a context.
pub open spec fn ctopk(d0: XDrv) -> CCtx6 {
    CCtx6 { id: -1, it: 0, snap: d0 }
}

/// With the resets `rho`, some path of the check as CBMC runs it (a plan of heads, with the slot
/// choices `chk`) reports.
pub open spec fn ccatchk(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    chk: spec_fn(nat) -> u8, d0: XDrv, rho: spec_fn(nat) -> bool) -> bool {
    exists|plan: spec_fn(nat) -> int|
        #[trigger] cfromk(evs, tr, lx, lp, rts, us, rho, chk, plan, ctopk(d0), 0, 0, d0, true)
}

/// Theorem 28 (several and nested loops, as CBMC runs the check, `k = 0`). Under theorem 25's
/// hypotheses, with the `usable` clauses `us(i)` of each loop execution naming tags older than
/// it, for any roots that each execution computes from the state where the path enters it
/// (`rts(i, de)`), some instance reports at an event `m` (theorem 20), and Kani's contract check
/// as CBMC runs it catches it: whatever pointers the paths reset (`rho`), some path of the check
/// reports. On the path, every execution entered with a head after its first runs its base pass
/// first (the first iteration from the snapshot, whose head is the snapshot itself), which
/// reports, or passes its latch check before the step pass from the path's head; inside a base
/// pass, every execution is left at its last head.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn theorem_kcontract_multi_dfcc(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>)
    requires
        xinit(d0),
        d0.s.expose_slots == 0,
        no_int(evs),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
        lx_ok(evs, lx, lp),
        forall|i: int| 0 <= i < lx.len() ==> #[trigger] cloop(evs, lx[i]),
        forall|i: nat, q: int|
            i < lx.len() && 0 <= q < us(i).len() ==> (#[trigger] us(i)[q]).0 < tree_run(evs.take(
                lx[i as int][0] as int))->Ok_0.count,
    ensures
        exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
            #[trigger] xreport(ch, evs, tr, codes, m, d0) && forall|rho: spec_fn(nat) -> bool|
                #[trigger] ccatchk(evs, tr, lx, lp, rts, us, cchk(ch, tr[m as int]), d0, rho),
{
    hide(xreport);
    hide(cfromk);
    hide(cinvk);
    theorem_kcomplete_noexp(evs, d0);
    let (ch, tr, codes, m) = choose|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
        #[trigger] xreport_noexp(ch, evs, tr, codes, m, d0);
    assert(xreport(ch, evs, tr, codes, m, d0));
    let kk = (evs.len() - 1) as int;
    assert(m < evs.len() && tr[0] == d0) by {
        reveal(xreport);
    }
    assert(evs.drop_last() =~= evs.take(kk));
    lemma_tree_take_ok(evs, m as int, kk);
    assert(cset(ch, evs, tr, codes, m, d0, lx, lp));
    assert(csetk(ch, evs, tr, codes, m, d0, lx, lp, us));
    let chk = cchk(ch, tr[m as int]);
    let e1 = evs.take(m as int + 1);
    lemma_cset_run(ch, evs, tr, codes, m, d0, lx, lp, m);
    lemma_cagree(ch, e1, tr, codes, 0, m);
    assert(evs.take(0) =~= Seq::<TEv>::empty());
    lemma_crel_start(d0);
    let c = ctopk(d0);
    let g = CGoal { kind: 0u8, pos: m, t: 0 };
    assert(cinvk(ch, evs, tr, codes, m, d0, lx, lp, rts, us, chk, c, 0, 0, d0, g)) by {
        reveal(cinvk);
    }
    assert forall|rho: spec_fn(nat) -> bool| #[trigger] ccatchk(evs, tr, lx, lp, rts, us, chk, d0,
        rho) by {
        let plan = lemma_cmaink(ch, evs, tr, codes, m, d0, lx, lp, rts, us, rho, chk, c, 0, 0, d0, g);
        assert(cfromk(evs, tr, lx, lp, rts, us, rho, chk, plan, ctopk(d0), 0, 0, d0, true));
    }
}

/// Theorem 28 with the frame model in place of A5, L2 and L4: each loop execution's heads are in
/// the code of one frame (`kf`), before the run's last event.
pub proof fn theorem_kcontract_multi_dfcc_frames(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>, fs: Seq<Frame>, kf: spec_fn(nat) -> int)
    requires
        xinit(d0),
        d0.s.expose_slots == 0,
        no_int(evs),
        frames_ok(evs, fs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
        lx_ok(evs, lx, lp),
        forall|i: int|
            0 <= i < lx.len() ==> #[trigger] fheads(fs, kf(i as nat), lx[i]) && lx[i][lx[i].len()
                - 1] < evs.len(),
        forall|i: nat, q: int|
            i < lx.len() && 0 <= q < us(i).len() ==> (#[trigger] us(i)[q]).0 < tree_run(evs.take(
                lx[i as int][0] as int))->Ok_0.count,
    ensures
        exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
            #[trigger] xreport(ch, evs, tr, codes, m, d0) && forall|rho: spec_fn(nat) -> bool|
                #[trigger] ccatchk(evs, tr, lx, lp, rts, us, cchk(ch, tr[m as int]), d0, rho),
{
    lemma_frames_a5(evs, fs);
    assert forall|i: int| 0 <= i < lx.len() implies #[trigger] cloop(evs, lx[i]) by {
        assert(fheads(fs, kf(i as nat), lx[i]));
        assert(cheads(evs, lx[i]));
        lemma_frames_cloop(evs, fs, kf(i as nat), lx[i]);
    }
    theorem_kcontract_multi_dfcc(evs, d0, lx, lp, rts, us);
}

} // verus!
