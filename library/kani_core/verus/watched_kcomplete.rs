// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Part E, phase 4: no missed failure in runs with
//! pointers created from integers. When the tree rejects an event of a run it accepted so far,
//! the instance of the code with `W` at the violating tag, `T` at the protector end that last
//! changed it (or at the end that fails), and the exposure slots at the first exposed tags,
//! reports at that event or gave up before it.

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
use crate::watched_kperm::*;
use crate::watched_kalarm::*;
use crate::watched_kcompose::{lemma_kapply_shape, kpick, lemma_m6_bit6, lemma_kend_parts};

verus! {

// =============================================================================================
// One slot
// =============================================================================================

/// A foreign access the tree rejects at a slot's tag is rejected by the slot's check, whatever
/// the slot's recorded difference (the differences only make a tag more damaged, which a
/// protected tag does not hide).
pub proof fn lemma_xsr_foreign_fail(x: WatchedSlot, n: WNode, main: bool, pend: bool, wr: bool)
    requires
        xsr(x, n, main, pend),
        kstep(n, K::F, wr) is None,
    ensures
        check_fn(x, false, true, wr) != WATCHED_OK,
{
}

/// A foreign access that changes a slot's tag makes the slot exact: the recorded differences
/// are all on tags such an access does not change.
pub proof fn lemma_xsr_change_exact(x: WatchedSlot, n: WNode, main: bool, pend: bool, wr: bool)
    requires
        xsr(x, n, main, pend),
        kstep(n, K::F, wr) is Some,
        kstep(n, K::F, wr)->Some_0 != n,
    ensures
        check_fn(x, false, true, wr) == WATCHED_OK,
        slot_node(step_fn(x, false, true, wr)) == kstep(n, K::F, wr)->Some_0,
{
    lemma_slot_check(x, false, true, wr);
    let c = xcnode(x, pend);
    if check_fn(x, false, true, wr) == WATCHED_OK {
        lemma_slot_step(x, false, true, wr);
        if x.maybe_disabled && !main {
            assert(dmg_le(c, n));
        }
    }
}

// =============================================================================================
// The end of `T` that last changed `W`'s tag
// =============================================================================================

/// The applied end of `T`'s (or `W`'s) protector, when its access changes the tag of another
/// slot `j`: slot `j` is exact after it.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub proof fn lemma_xexact_t_change(a: AbsState, d: XDrv, pend: u8, t: nat, i: int, j: int)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        fact1(a),
        fact2(a),
        t < a.count,
        t < d.tags.len(),
        0x40u8 <= d.tags[t as int] < 0x80u8,
        0 <= i < 2,
        kslot(d.s, i).chosen,
        d.hold[i] == t,
        kslot(d.s, i).anc == kbelow(d.tags[t as int]),
        kslot_of(d.s, kbelow(d.tags[t as int])) == kbit(i),
        kbelow(d.tags[t as int]) != 0u8,
        forall|jj: int|
            0 <= jj < 6 ==> ((kbit(i) & #[trigger] kbit(jj)) != 0u8) == (kslot(d.s, jj).chosen
                && d.hold[jj] == t),
        tree_end(a, t) is Ok,
        !kgiveup(kend(d.s, d.tags[t as int]).0),
        0 <= j < 6,
        j != i,
        kslot(d.s, j).chosen,
        of_node(xend_mid(a, t).nodes[d.hold[j]]) != of_node(a.nodes[d.hold[j]]),
    ensures
        xexact(tree_end(a, t)->Ok_0, XDrv { s: kend(d.s, d.tags[t as int]).1, ..d }, j),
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
    lemma_xwt_nocell(a, d);
    assert(xperm_j(a, d, pend, i));
    assert(xslot_ok(a, d, i));
    lemma_xsr_end(x, n, x.tree == 0, pend & kbit(i) != 0u8);
    let bit = kbit(i);
    assert(1u8 & 3u8 == 1u8 && 2u8 & 3u8 == 2u8) by (bit_vector);
    assert(p.ends & 3u8 == bit);
    lemma_kwild_slots_j(a, d, i);
    let ws = kwild_slots(s);
    assert((bit & ws != 0u8) == (ws & bit != 0u8)) by (bit_vector);
    // The end applies: otherwise the tree changes no tag but `t`.
    assert(end_cond(n) && n.main);
    assert(!acc.in_wild_tree);
    assert(!acc.many);
    let l = local_set(a, t);
    let f = end_foreign(a, t);
    let wr = n.perm == Perm::Active;
    let lm = acc.local;
    let fm = acc.foreign;
    assert(!s.many_exposed || kwild_slots(s) == 0u8);
    lemma_xmasks_end_wt(a, d, t, i, j);
    let b = tapply(a, l, f, wr)->Some_0;
    assert(xend_mid(a, t) == b);
    let h = d.hold[j];
    assert(xslot_ok(a, d, j));
    assert(xinj(d, i, j));
    // A `Cell`'s tag sees no end access: slot `j` holds none.
    if d.s.cell & kbit(j) != 0u8 {
        lemma_tapply(a, l, f, wr);
        reveal(end_foreign);
        assert(apply_step(a, l, f, h, wr) == Some(a.nodes[h]));
        assert(false);
    }
    lemma_xtree_step(a, l, f, wr, h);
    // Only a foreign access changes another slot's tag.
    lemma_end_slot_change(a, t, h);
    assert(kof(l, f, h) is F) by {
        if kof(l, f, h) is L {
            reveal(end_foreign);
            assert(a.nodes[t].ancestors.contains(h));
        }
    }
    let y = kslot(s, j);
    assert(xperm_j(a, d, pend, j));
    let nh = of_node(a.nodes[h]);
    lemma_xsr_change_exact(y, nh, y.tree == 0, pend & kbit(j) != 0u8, wr);
    // The code's end access: `W`'s check, then every slot's step.
    lemma_kmasks_j(s, j);
    assert(kind_of(lm & kbit(j) != 0u8, fm & kbit(j) != 0u8) is F);
    assert(lm & kbit(j) == 0u8 && fm & kbit(j) != 0u8);
    let r = kapply(s, lm, fm, wr);
    lemma_kapply_j(s, lm, fm, wr, j);
    assert forall|jj: int| 0 <= jj < 6 implies #[trigger] xmasks_j(a, d, l, f, lm, fm, 0u8, jj) by {
        lemma_xmasks_end_wt(a, d, t, i, jj);
    }
    lemma_sep_end(a, t);
    lemma_xprel_apply(a, d, pend, l, f, wr, lm, fm, 0u8, false);
    assert(r.0 == WATCHED_OK);
    assert(kslot(r.1, j) == step_fn(y, false, true, wr));
    // The unprotect leaves slot `j`.
    lemma_kunprotect_j(r.1, bit, j);
    lemma_kbit_pair(i, j);
    assert(bit & kbit(j) == 0u8);
    lemma_slot_unprotect(step_fn(y, false, true, wr));
    assert(tree_end(a, t) == Out::Ok(set_node(b, t, unprotect(b.nodes[t]))));
    assert(h != t);
}

// =============================================================================================
// The failing event, for an instance that watches the right tags
// =============================================================================================

/// `W` holds `y`.
pub open spec fn xwhold(d: XDrv, y: nat) -> bool {
    kslot(d.s, 0).chosen && d.hold[0] == y
}

/// `T` holds `t`.
pub open spec fn xthold(d: XDrv, t: nat) -> bool {
    kslot(d.s, 1).chosen && d.hold[1] == t
}

/// An access the tree cannot decide (unknown pointer, unknown exposure): the code gives up.
pub proof fn lemma_kfail_unsup(a: AbsState, d: XDrv, p: TPtr, wr: bool)
    requires
        xrel(a, d),
        tree_access(a, p, wr) is Unsup,
    ensures
        kaccess(d.s, xtag(d, p), wr, true).0 != WATCHED_OK,
{
    hide(kwild);
    hide(kapply);
    lemma_klost(d.s);
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    match p {
        TPtr::Int => {
            reveal(tree_wild);
            assert(a.unknown_exposed);
            lemma_kaccess_wild_branch(d.s, WATCHED_EXPOSED_TAG, wr);
        },
        TPtr::Tag(e) => {
            if e < a.count {
                assert(xtag_ok(a, d, e));
                let c = d.tags[e as int];
                let x = eff(a, e);
                lemma_main_sets(a, e, e);
                assert(!a.nodes[x].main);
                reveal(tree_wild);
                assert(a.unknown_exposed);
                lemma_kaccess_wild_branch(d.s, c, wr);
                if c != WATCHED_UNKNOWN_TAG {
                    assert(ktree_of(d.s, c) != 0);
                }
            }
        },
        TPtr::Unknown => {},
    }
}

/// An access through a tag of the allocation's tree that the tree rejects at `y`, with `W`
/// holding `y` exactly: `W`'s check rejects it.
pub proof fn lemma_kfail_main(a: AbsState, d: XDrv, pend: u8, e: nat, wr: bool, y: nat)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        e < a.count,
        a.nodes[eff(a, e)].main,
        xwhold(d, y),
        xexact(a, d, 0),
        apply_step(a, local_set(a, eff(a, e)), foreign_set(a, eff(a, e)), y, wr) is None,
    ensures
        kaccess(d.s, xtag(d, TPtr::Tag(e)), wr, true).0 != WATCHED_OK,
{
    hide(kapply);
    hide(kwrote);
    lemma_klost(d.s);
    if !d.s.lost {
        lemma_xstr_get(a, d);
        lemma_xwt_nocell(a, d);
        assert(xtag_ok(a, d, e));
        let c = d.tags[e as int];
        assert(c != WATCHED_UNKNOWN_TAG);
        assert(c <= 0xCDu8);
        let x = eff(a, e);
        let l = local_set(a, x);
        let f = foreign_set(a, x);
        assert(d.s.tree_count == 0 || ktree_of(d.s, c) == 0);
        lemma_kaccess_main_branch(d.s, c, wr);
        let b = kbelow(c);
        lemma_xmasks_main(a, d, e, 0);
        lemma_kapply_j(d.s, b, !b & 63u8, wr, 0);
        lemma_apply_step(a, l, f, y, wr);
        lemma_xprel_get(a, d, pend);
        assert(xperm_j(a, d, pend, 0));
        let w = kslot(d.s, 0);
        assert(slot_ok(w));
        lemma_slot_check(w, b & kbit(0) != 0u8, (!b & 63u8) & kbit(0) != 0u8, wr);
    }
}

/// A deallocation whose write the tree accepts, after which `z` is strongly protected and
/// initialized, with `W` holding `z`: the code reports it.
pub proof fn lemma_kfail_strong(a: AbsState, d: XDrv, p: TPtr, z: nat)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        tree_access(a, p, true) is Ok,
        z < a.count,
        ({
            let n = tree_access(a, p, true)->Ok_0.nodes[z];
            n.protected && n.strong && n.initialized && !n.cell
        }),
        xwhold(d, z),
    ensures
        kdealloc(d.s, xtag(d, p), true).0 != WATCHED_OK,
{
    hide(kaccess);
    hide(tree_access);
    let r = kaccess(d.s, xtag(d, p), true, true);
    if r.0 == WATCHED_OK {
        let m = tree_access(a, p, true)->Ok_0;
        lemma_xprel_access(a, d, p, true);
        let d2 = XDrv { s: r.1, ..d };
        lemma_xprel_get(m, d2, 0u8);
        assert(xperm_j(m, d2, 0u8, 0));
        lemma_kaccess_kshape(d.s, xtag(d, p), true, true);
        lemma_kshape_j(d.s, r.1, 0);
        lemma_xwt_nocell(a, d);
        assert(kslot(r.1, 0).chosen);
        let w = kslot(r.1, 0);
        assert(w.protected && w.strong && w.initialized);
    }
}

/// The end of the protector of a tag of a wildcard tree whose access the tree cannot decide,
/// with `W` holding it: the code gives up (`ACCESS_UNKNOWN_WILDCARD`).
pub proof fn lemma_kfail_end_unsup(a: AbsState, d: XDrv, pend: u8, t: nat)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        t < a.count,
        end_cond(a.nodes[t]),
        !a.nodes[t].main,
        xwhold(d, t) || d.s.lost,
    ensures
        kend(d.s, d.tags[t as int]).0 != WATCHED_OK,
{
    hide(kend);
    lemma_klost(d.s);
    if !d.s.lost {
        let s = d.s;
        lemma_xstr_get(a, d);
        assert(xslot_ok(a, d, 0));
        let c = d.tags[t as int];
        assert(0x40u8 <= c < 0x80u8) by {
            let an = kslot(s, 0).anc;
            assert(an < 64 ==> 0x40u8 <= (0x40u8 | an) && (0x40u8 | an) < 0x80u8) by (bit_vector);
        }
        let i = lemma_kend_own(a, d, t);
        assert(xinj(d, 0, i));
        assert(i == 0);
        lemma_kend_plan_own(s, c, 0);
        lemma_kend_skip_same(s, c);
        lemma_kend_parts(s, c);
        lemma_kend_code(s, c);
        let acc = kend_acc(s, s, c);
        lemma_xprel_get(a, d, pend);
        assert(xperm_j(a, d, pend, 0));
        let w = kslot(s, 0);
        lemma_xsr_end(w, a.nodes[t], w.tree == 0, pend & kbit(0) != 0u8);
        assert(acc.applies);
        lemma_kwild_slots_j(a, d, 0);
        assert(1u8 & 3u8 == 1u8) by (bit_vector);
        let ws = kwild_slots(s);
        assert(ws & 1u8 != 0u8 ==> 1u8 & ws != 0u8) by (bit_vector);
        assert(acc.in_wild_tree);
    }
}

/// The end of the protector of `t`, held by `T`, whose access the tree rejects at `y`, held by
/// `W`: the code reports it (or gives up on too many exposed tags).
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_kfail_end_apply(a: AbsState, d: XDrv, pend: u8, t: nat, y: nat)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        fact1(a),
        fact2(a),
        t < a.count,
        end_cond(a.nodes[t]),
        a.nodes[t].main,
        apply_step(a, local_set(a, t), end_foreign(a, t), y, a.nodes[t].perm == Perm::Active)
            is None,
        xthold(d, t),
        xwhold(d, y),
    ensures
        kend(d.s, d.tags[t as int]).0 != WATCHED_OK,
{
    hide(kend);
    lemma_klost(d.s);
    if !d.s.lost {
        let s = d.s;
        let c = d.tags[t as int];
        lemma_xstr_get(a, d);
        assert(xslot_ok(a, d, 1));
        assert(0x40u8 <= c < 0x80u8) by {
            let an = kslot(s, 1).anc;
            assert(an < 64 ==> 0x40u8 <= (0x40u8 | an) && (0x40u8 | an) < 0x80u8) by (bit_vector);
        }
        let i = lemma_kend_own(a, d, t);
        assert(xinj(d, 1, i));
        assert(i == 1);
        lemma_kend_plan_own(s, c, 1);
        lemma_kend_skip_same(s, c);
        lemma_kend_parts(s, c);
        lemma_kend_code(s, c);
        let acc = kend_acc(s, s, c);
        let n = a.nodes[t];
        lemma_xprel_get(a, d, pend);
        assert(xperm_j(a, d, pend, 1));
        let x = kslot(s, 1);
        lemma_xsr_end(x, n, x.tree == 0, pend & kbit(1) != 0u8);
        let bit = kbit(1);
        assert(1u8 & 3u8 == 1u8 && 2u8 & 3u8 == 2u8) by (bit_vector);
        lemma_kwild_slots_j(a, d, 1);
        let ws = kwild_slots(s);
        assert((bit & ws != 0u8) == (ws & bit != 0u8)) by (bit_vector);
        assert(!acc.in_wild_tree);
        if !acc.many {
            assert(acc.go);
            let l = local_set(a, t);
            let f = end_foreign(a, t);
            let wr = n.perm == Perm::Active;
            assert(!s.many_exposed || kwild_slots(s) == 0u8);
            lemma_xmasks_end_wt(a, d, t, 1, 0);
            lemma_apply_step(a, l, f, y, wr);
            assert(xslot_ok(a, d, 0));
            // The failure is foreign: an ancestor of a protected initialized tag accepts the
            // end's local access (`anc_ok`).
            assert(kof(l, f, y) is F) by {
                if kof(l, f, y) is L {
                    reveal(ti);
                    assert(l.contains(y));
                    if y != t {
                        assert(anc_ok(of_node(a.nodes[t]), of_node(a.nodes[y])));
                    }
                }
            }
            lemma_kmasks_j(s, 0);
            let lm = acc.local;
            let fm = acc.foreign;
            assert(lm & kbit(0) == 0u8 && fm & kbit(0) != 0u8);
            assert(xperm_j(a, d, pend, 0));
            let w = kslot(s, 0);
            lemma_xsr_foreign_fail(w, of_node(a.nodes[y]), w.tree == 0, pend & kbit(0) != 0u8, wr);
            lemma_kapply_j(s, lm, fm, wr, 0);
        }
    }
}

/// The slots see the undefined behavior of a wildcard access if `W` holds a witness of the third
/// kind (a tag above every candidate, younger than the source tree's root).
pub proof fn lemma_kfail_sw_ub(a: AbsState, d: XDrv, t: u8, wr: bool, u: Option<nat>)
    requires
        xdec_pre(a, d, t, wr),
        wild_ub(a, xown_set(a, d, t), xroot(d, t), wr),
        xroot(d, t) is Some && (exists|v: nat|
            #[trigger] wmain_local(a, xown_set(a, d, t), v, wr) && v > xroot(d, t)->Some_0)
            ==> u is Some,
        u is Some ==> xwhold(d, u->Some_0) && wmain_local(a, xown_set(a, d, t), u->Some_0, wr)
            && xroot(d, t) is Some && u->Some_0 > xroot(d, t)->Some_0,
    ensures
        sw_ub(a, xset2(a, d), xown_set(a, d, t), xroot(d, t), wr),
{
    let own = xown_set(a, d, t);
    let root = xroot(d, t);
    let ss = xset2(a, d);
    lemma_xdec_thm11_pre(a, d, t, wr);
    theorem_wild_slots(a, ss, own, root, wr);
    if u is Some {
        let v = u->Some_0;
        lemma_xset_has(d, 0);
        assert(xset(d).contains(v));
        assert(ss.contains(v));
        lemma_xstr_get(a, d);
        assert(root_ok(a));
        assert(!rx(a)) by {
            if rx(a) {
                assert(wmain_cand(a, own, 0nat, wr)) by {
                    reveal(ti);
                }
                assert(a.nodes[0nat].ancestors.contains(v));
                reveal(ti);
            }
        }
        assert forall|c: nat| #[trigger] sw_mcand(a, ss, own, wr, c) implies a.nodes[
            c].ancestors.contains(v) by {}
        assert(sw_main_local(a, ss, own, wr, v));
    }
}

/// An access through a pointer created from an integer that the tree rejects: the code reports
/// it or gives up, if `W` holds the tag the tree rejects it at.
pub proof fn lemma_kfail_wild_int(a: AbsState, d: XDrv, wr: bool, y: nat)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        tree_access(a, TPtr::Int, wr) is Ub,
        ({
            let w = wild_access(a, ISet::empty(), None, wr);
            !wild_ub(a, ISet::empty(), None, wr) ==> xwhold(d, y) && xexact(a, d, 0) && apply_step(
                a, w.1, w.2, y, wr) is None
        }),
    ensures
        kaccess(d.s, WATCHED_EXPOSED_TAG, wr, true).0 != WATCHED_OK,
{
    hide(kaccess);
    hide(kwild);
    hide(kapply);
    hide(kwild_local);
    hide(kwild_foreign);
    hide(kwild_pre);
    let s = d.s;
    lemma_klost(s);
    lemma_kaccess_wild_branch(s, WATCHED_EXPOSED_TAG, wr);
    if s.lost {
    } else if !(s.exposed_values && !s.unknown_exposed) {
    } else {
        let pre = kwild_pre(s, wr, 0u8, 0u8, false);
        lemma_kwild_pre_cases(s, wr, 0u8, 0u8, false);
        lemma_kwild_code(s, wr, 0u8, 0u8, false, 0u8, 0u8);
        if pre == WATCHED_OK {
            lemma_xcand_from_prel(a, d, 0u8, wr);
            assert(xdec_pre(a, d, 0u8, wr));
            theorem_kwild(a, d, 0u8, wr);
            assert(xown_set(a, d, 0u8) == ISet::<nat>::empty() && xroot(d, 0u8) == None::<nat>);
            reveal(tree_wild);
            assert(!a.unknown_exposed);
            if wild_ub(a, ISet::empty(), None, wr) {
                lemma_kfail_sw_ub(a, d, 0u8, wr, None);
            } else {
                let w = wild_access(a, ISet::empty(), None, wr);
                lemma_tapply(a, w.1, w.2, wr);
                let lm = 0u8 | kwild_local(s, wr, 0u8);
                let fm = 0u8 | kwild_foreign(s, wr, 0u8, 0u8, false);
                lemma_xmasks_wild_int(a, d, wr, 0);
                lemma_kfail_masks_w(a, d, 0u8, w.1, w.2, wr, lm, fm, 0u8, y);
            }
        }
    }
}

/// `W`'s check, with `W` exact and its masks the tree's, rejects an access the tree rejects at
/// `W`'s tag.
pub proof fn lemma_kfail_masks_w(a: AbsState, d: XDrv, pend: u8, l: ISet<nat>, f: ISet<nat>,
    wr: bool, lm: u8, fm: u8, local0: u8, y: nat)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        xwhold(d, y),
        xexact(a, d, 0),
        xmasks_j(a, d, l, f, lm, fm, local0, 0),
        apply_step(a, l, f, y, wr) is None,
    ensures
        kapply(d.s, lm, fm, wr).0 != WATCHED_OK,
{
    hide(kapply);
    lemma_kapply_j(d.s, lm, fm, wr, 0);
    lemma_apply_step(a, l, f, y, wr);
    lemma_xprel_get(a, d, pend);
    lemma_xwt_nocell(a, d);
    assert(xperm_j(a, d, pend, 0));
    let w = kslot(d.s, 0);
    assert(slot_ok(w));
    lemma_slot_check(w, lm & kbit(0) != 0u8, fm & kbit(0) != 0u8, wr);
}

/// An access through a tag of a wildcard tree that the tree rejects: the code reports it or
/// gives up, if `W` holds the tag the tree rejects it at, or a witness of the third kind.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_kfail_wild_tag(a: AbsState, d: XDrv, e: nat, wr: bool, y: nat, u: Option<nat>)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        e < a.count,
        !a.nodes[eff(a, e)].main,
        tree_access(a, TPtr::Tag(e), wr) is Ub,
        ({
            let x = eff(a, e);
            let r = lowest(a, x);
            let own = tree_set(a, r);
            let w = wild_access(a, own, Some(r), wr);
            let ls = wild_src_sets(a, x, w.1, w.2);
            &&& (exists|v: nat| #[trigger] wmain_local(a, own, v, wr) && v > r) ==> u is Some
            &&& u is Some ==> xwhold(d, u->Some_0) && wmain_local(a, own, u->Some_0, wr)
                && u->Some_0 > r
            &&& !wild_ub(a, own, Some(r), wr) ==> xwhold(d, y) && xexact(a, d, 0) && apply_step(a,
                ls.0, ls.1, y, wr) is None
        }),
    ensures
        kaccess(d.s, xtag(d, TPtr::Tag(e)), wr, true).0 != WATCHED_OK,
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
    lemma_xstr_get(a, d);
    assert(xtag_ok(a, d, e));
    if s.lost {
    } else if c == WATCHED_UNKNOWN_TAG {
        reveal(kaccess);
    } else if s.unknown_exposed {
        assert(ktree_of(s, c) != 0);
    } else {
        let t = ktree_of(s, c);
        assert(1 <= t <= s.tree_count);
        let own = ktree_slots(s, t);
        let older = s.tree_older[t as int];
        assert(own == xown(d, t) && older == xolder(d, t));
        let bl = kbelow(c);
        let pre = kwild_pre(s, wr, own, older, true);
        lemma_kwild_pre_cases(s, wr, own, older, true);
        lemma_kwild_code(s, wr, own, older, true, bl, own & !bl);
        if pre == WATCHED_OK {
            lemma_xcand_from_prel(a, d, own, wr);
            assert(xdec_pre(a, d, t, wr));
            let x = eff(a, e);
            lemma_main_sets(a, e, e);
            lemma_lowest_root(a, d, x, t);
            let r = d.roots[t as int];
            let ownset = tree_set(a, r);
            assert(ownset == xown_set(a, d, t) && Some(r) == xroot(d, t));
            theorem_kwild(a, d, t, wr);
            assert(tree_access(a, TPtr::Tag(e), wr) == tree_wild(a, Some(x), wr));
            reveal(tree_wild);
            assert(!a.unknown_exposed);
            lemma_wild_code(a, ownset, Some(r), wr);
            if wild_ub(a, ownset, Some(r), wr) {
                lemma_kfail_sw_ub(a, d, t, wr, u);
            } else {
                let w = wild_access(a, ownset, Some(r), wr);
                let ls = wild_src_sets(a, x, w.1, w.2);
                let lm = bl | kwild_local(s, wr, own);
                let fm = (own & !bl) | kwild_foreign(s, wr, own, older, true);
                lemma_xmasks_wild_tag(a, d, e, t, wr, 0);
                lemma_kfail_masks_w(a, d, 0u8, ls.0, ls.1, wr, lm, fm, bl, y);
            }
        }
    }
}

// =============================================================================================
// The instance: `W` and `T` hold their targets
// =============================================================================================

/// The choices put `W` at `y` and `T` at `tt` (and nowhere else).
pub open spec fn xtargets(ch: spec_fn(nat) -> u8, y: Option<nat>, tt: Option<nat>) -> bool {
    &&& forall|n: nat| #[trigger] ch(n) == 0u8 ==> y == Some(n)
    &&& forall|n: nat| #[trigger] ch(n) == 1u8 ==> tt == Some(n)
    &&& y is Some ==> ch(y->Some_0) == 0u8
    &&& tt is Some ==> ch(tt->Some_0) == 1u8
}

/// `W` holds `y` from its creation on, unless the code lost it; `T` holds `tt` likewise, if it is
/// protected.
pub open spec fn xhold_inv(a: AbsState, d: XDrv, y: Option<nat>, tt: Option<nat>) -> bool {
    &&& kslot(d.s, 0).chosen ==> y is Some && d.hold[0] == y->Some_0
    &&& y is Some && y->Some_0 < a.count && !a.nodes[y->Some_0].cell && d.tags[y->Some_0 as int]
        != WATCHED_UNKNOWN_TAG ==> kslot(d.s, 0).chosen
    &&& kslot(d.s, 1).chosen ==> tt is Some && d.hold[1] == tt->Some_0
    &&& tt is Some && tt->Some_0 < a.count && !a.nodes[tt->Some_0].cell && d.tags[tt->Some_0 as int]
        != WATCHED_UNKNOWN_TAG && a.nodes[tt->Some_0].protected ==> kslot(d.s, 1).chosen
}

pub proof fn lemma_xhold_init(d: XDrv, y: Option<nat>, tt: Option<nat>)
    requires
        xinit(d),
        y is Some ==> y->Some_0 != 0,
        tt is Some ==> tt->Some_0 != 0,
    ensures
        xhold_inv(tree_init(), d, y, tt),
{
    let a = tree_init();
    assert(root_node().protected == false);
}

/// The facts of a retag the slot invariants use.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xhold_nb_facts(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, p: TPtr, g: Retag,
    j: int)
    requires
        xrel(a, d),
        root_ok(tree_new_tag(a, p, g)),
        0 <= j < 2,
    ensures
        ({
            let n = d.tags.len() as nat;
            let c = ch(n);
            let b = tree_new_tag(a, p, g);
            let pl = xpl(d, p, g, c);
            let d2 = xnew(c, d, p, g, xs2(d, p, g, c));
            &&& n == a.count
            &&& !pl.other
            &&& b.count == a.count || b.count == a.count + 1
            &&& forall|t: nat| t < a.count ==> #[trigger] b.nodes[t] == a.nodes[t]
            &&& b.count == a.count + 1 ==> d2.tags == d.tags.push(xc2(d, p, g, c))
            &&& b.count == a.count + 1 ==> b.nodes[n].cell == pl.is_cell && b.nodes[n].protected
                == (g.is_protected && !pl.is_cell)
            &&& b.count == a.count ==> d2.tags == d.tags
            &&& kslot(d2.s, j).chosen == (kslot(d.s, j).chosen || kpick(pl, j))
            &&& d2.hold[j] == (if kpick(pl, j) { n } else { d.hold[j] })
            &&& kpick(pl, j) ==> pl.fresh && !kslot(d.s, j).chosen
            &&& b.count == a.count + 1 && xc2(d, p, g, c) != WATCHED_UNKNOWN_TAG && !pl.is_cell
                ==> pl.fresh
            &&& pl.fresh_ref == (pl.fresh && !pl.is_cell)
            &&& j == 0 ==> (kpick(pl, j) == (pl.fresh_ref && c == 0u8 && !kslot(d.s, 0).chosen))
            &&& j == 1 ==> (kpick(pl, j) == (pl.fresh_ref && c == 1u8 && !kslot(d.s, 1).chosen
                && g.is_protected))
        }),
{
    hide(knb_state);
    hide(knb_tag);
    let n = d.tags.len() as nat;
    let c = ch(n);
    let b = tree_new_tag(a, p, g);
    let pl = xpl(d, p, g, c);
    let s2 = xs2(d, p, g, c);
    lemma_xstr_get(a, d);
    lemma_new_tag_tree(a, p, g);
    lemma_xnb_picks(d, p, g, c);
    lemma_xnew_parts(c, d, p, g, s2);
    lemma_xnb_tag(d, p, g, c);
    lemma_xnb_state(d, p, g, c, j);
    reveal(fill_fn);
    assert(!pl.other) by {
        match p {
            TPtr::Tag(q) => {
                if q < a.count {
                    assert(xtag_ok(a, d, q));
                }
            },
            _ => {},
        }
    }
    match p {
        TPtr::Tag(q) => {
            if q < a.count {
                assert(xadds(d, p, g));
                assert(b.nodes[n] == new_node(a, Some(q), n, g));
            }
        },
        TPtr::Int => {
            if !new_is_cell(g) {
                assert(b.nodes[n] == new_node(a, None, n, g));
            }
        },
        TPtr::Unknown => {},
    }
}

/// A retag keeps the invariant: the new tag fills `W` if it is `y` and the code knows it, and
/// `T` if it is `tt`, protected and known.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xhold_new_tag(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, p: TPtr, g: Retag,
    y: Option<nat>, tt: Option<nat>)
    requires
        xrel(a, d),
        xtargets(ch, y, tt),
        xhold_inv(a, d, y, tt),
        root_ok(tree_new_tag(a, p, g)),
    ensures
        xhold_inv(tree_new_tag(a, p, g), xnew(ch(d.tags.len() as nat), d, p, g, xs2(d, p, g,
            ch(d.tags.len() as nat))), y, tt),
{
    let n = d.tags.len() as nat;
    let c = ch(n);
    let b = tree_new_tag(a, p, g);
    let pl = xpl(d, p, g, c);
    let d2 = xnew(c, d, p, g, xs2(d, p, g, c));
    lemma_xhold_nb_facts(ch, a, d, p, g, 0);
    lemma_xhold_nb_facts(ch, a, d, p, g, 1);
    lemma_xstr_get(a, d);
    if kslot(d.s, 0).chosen {
        assert(xslot_ok(a, d, 0));
    }
    if kslot(d.s, 1).chosen {
        assert(xslot_ok(a, d, 1));
    }
    if y is Some {
        let v = y->Some_0;
        if v < b.count && !b.nodes[v].cell && d2.tags[v as int] != WATCHED_UNKNOWN_TAG {
            if v == a.count {
                assert(c == 0u8);
                assert(kpick(pl, 0));
            } else {
                assert(b.nodes[v] == a.nodes[v]);
            }
        }
    }
    if tt is Some {
        let v = tt->Some_0;
        if v < b.count && !b.nodes[v].cell && d2.tags[v as int] != WATCHED_UNKNOWN_TAG
            && b.nodes[v].protected {
            if v == a.count {
                assert(c == 1u8);
                assert(kpick(pl, 1));
            } else {
                assert(b.nodes[v] == a.nodes[v]);
            }
        }
    }
}

// =============================================================================================
// The tags the code loses
// =============================================================================================

/// A tag the code lost is never protected and initialized unless the code lost a protected
/// reference (`lost`), and every descendant of a lost tag is lost.
pub open spec fn xukn_inv(a: AbsState, d: XDrv) -> bool {
    &&& forall|e: nat|
        e < a.count && #[trigger] d.tags[e as int] == WATCHED_UNKNOWN_TAG && !a.nodes[e].cell
            ==> !(a.nodes[e].protected && a.nodes[e].initialized) || d.s.lost
    &&& forall|e: nat, x: nat|
        #![trigger d.tags[e as int], a.nodes[x].ancestors.contains(e)]
        e < a.count && x < a.count && d.tags[e as int] == WATCHED_UNKNOWN_TAG
            && a.nodes[x].ancestors.contains(e) ==> d.tags[x as int] == WATCHED_UNKNOWN_TAG
}

/// One tag's step initializes it only if the access is local to it.
pub proof fn lemma_kstep_init(n: WNode, k: K, wr: bool)
    requires
        kstep(n, k, wr) is Some,
    ensures
        kstep(n, k, wr)->Some_0.initialized ==> n.initialized || k is L,
        kstep(n, k, wr)->Some_0.protected == n.protected,
{
}

/// An access with local tags `l`: it initializes only tags of `l`, and protects none.
pub proof fn lemma_tapply_init(a: AbsState, l: ISet<nat>, f: ISet<nat>, wr: bool)
    requires
        tapply(a, l, f, wr) is Some,
    ensures
        ({
            let b = tapply(a, l, f, wr)->Some_0;
            &&& b.count == a.count
            &&& forall|e: nat|
                e < a.count && #[trigger] b.nodes[e].initialized && !a.nodes[e].initialized
                    ==> l.contains(e)
            &&& forall|e: nat| e < a.count ==> #[trigger] b.nodes[e].protected
                == a.nodes[e].protected
        }),
{
    let b = tapply(a, l, f, wr)->Some_0;
    lemma_tapply(a, l, f, wr);
    assert forall|e: nat| e < a.count && #[trigger] b.nodes[e].initialized
        && !a.nodes[e].initialized implies l.contains(e) by {
        lemma_xtree_step(a, l, f, wr, e);
        lemma_kstep_init(of_node(a.nodes[e]), kof(l, f, e), wr);
    }
    assert forall|e: nat| e < a.count implies #[trigger] b.nodes[e].protected
        == a.nodes[e].protected by {
        lemma_xtree_step(a, l, f, wr, e);
        lemma_kstep_init(of_node(a.nodes[e]), kof(l, f, e), wr);
    }
}

/// An access initializes only its local tags: ancestors of the tag it goes through, and tags of
/// the allocation's tree.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_access_init_local(a: AbsState, p: TPtr, wr: bool)
    requires
        ti(a),
        tree_access(a, p, wr) is Ok,
    ensures
        ({
            let b = tree_access(a, p, wr)->Ok_0;
            &&& b.count == a.count
            &&& forall|e: nat|
                e < a.count && #[trigger] b.nodes[e].initialized && !a.nodes[e].initialized ==> (
                p is Tag && p->Tag_0 < a.count && a.nodes[p->Tag_0].ancestors.contains(e))
                    || a.nodes[e].main
            &&& forall|e: nat| e < a.count ==> #[trigger] b.nodes[e].protected
                == a.nodes[e].protected
        }),
{
    hide(wild_access);
    let b = tree_access(a, p, wr)->Ok_0;
    match p {
        TPtr::Int => {
            lemma_tree_wild_ok(a, None, wr);
            let w = wild_access(a, ISet::empty(), None, wr);
            lemma_tapply_init(a, w.1, w.2, wr);
            assert forall|e: nat| #[trigger] w.1.contains(e) implies a.nodes[e].main by {
                reveal(wild_access);
            }
        },
        TPtr::Tag(q) => {
            lemma_main_sets(a, q, q);
            let x = eff(a, q);
            if a.nodes[x].main {
                let l = local_set(a, x);
                let f = foreign_set(a, x);
                lemma_tapply_init(a, l, f, wr);
                assert forall|e: nat| e < a.count && #[trigger] l.contains(e) implies a.nodes[
                    q].ancestors.contains(e) by {
                    lemma_main_sets(a, q, e);
                }
            } else {
                lemma_tree_wild_ok(a, Some(x), wr);
                let r = lowest(a, x);
                let own = tree_set(a, r);
                let w = wild_access(a, own, Some(r), wr);
                let ls = wild_src_sets(a, x, w.1, w.2);
                lemma_tapply_init(a, ls.0, ls.1, wr);
                assert forall|e: nat| e < a.count && #[trigger] ls.0.contains(e) implies a.nodes[
                    q].ancestors.contains(e) || a.nodes[e].main by {
                    lemma_main_sets(a, q, e);
                    reveal(wild_access);
                }
            }
        },
        TPtr::Unknown => {},
    }
}

/// The code never clears `lost`.
pub proof fn lemma_klost_keep(s: KState, tag: u8, wr: bool, mw: bool, trk: bool)
    ensures
        kaccess(s, tag, wr, mw).1.lost == s.lost,
        kdealloc(s, tag, mw).1.lost == s.lost,
        kend(s, tag).1.lost == s.lost,
        kexpose(s, tag, trk).1.lost == s.lost,
{
    hide(kapply);
    hide(kwild);
    hide(kwrote);
    hide(kend_skip);
    hide(kend_plan);
    hide(kend_acc);
    hide(kunprotect);
    lemma_klost(s);
    if !s.lost {
        let known = tag <= 0xCD;
        let mask = if known { 63u8 } else { 0u8 };
        let below = kbelow(tag);
        assert(forall|l: u8, f: u8, w: bool| #[trigger] kapply(s, l, f, w).1.lost == s.lost) by {
            reveal(kapply);
        }
        assert(forall|x: KState, w: bool| #[trigger] kwrote(x, w).lost == x.lost) by {
            reveal(kwrote);
        }
        assert(forall|w: bool, own: u8, older: u8, ho: bool, l0: u8, f0: u8| #[trigger] kwild(s, w,
            own, older, ho, l0, f0).1.lost == s.lost) by {
            reveal(kwild);
            reveal(kapply);
        }
        lemma_kend_parts(s, tag);
        assert(kend_skip(s, tag).lost == s.lost) by {
            reveal(kend_skip);
        }
        assert(forall|x: KState, e: u8| #[trigger] kunprotect(x, e).lost == x.lost) by {
            reveal(kunprotect);
        }
        let s1 = kend_skip(s, tag);
        let ac = kend_acc(s, s1, tag);
        assert(kapply(s1, ac.local, ac.foreign, ac.go && ac.is_write).1.lost == s1.lost) by {
            reveal(kapply);
        }
    }
}

/// The code gives up on an access through the unknown tag, or through a pointer created from an
/// integer when no exposure is noted.
pub proof fn lemma_kaccess_unknown(s: KState, wr: bool)
    ensures
        kaccess(s, WATCHED_UNKNOWN_TAG, wr, true).0 != WATCHED_OK,
        !s.exposed_values ==> kaccess(s, WATCHED_EXPOSED_TAG, wr, true).0 != WATCHED_OK,
{
    hide(kwild);
    hide(kapply);
    hide(kwrote);
}

/// A state change that keeps every tag's node, place and code tag keeps the invariant.
pub proof fn lemma_xukn_same(a: AbsState, d: XDrv, b: AbsState, d2: XDrv)
    requires
        xukn_inv(a, d),
        b.count == a.count,
        forall|t: nat| t < a.count ==> of_node(#[trigger] b.nodes[t]) == of_node(a.nodes[t])
            && same_shape(b.nodes[t], a.nodes[t]),
        d2.tags == d.tags,
        d2.s.lost == d.s.lost,
    ensures
        xukn_inv(b, d2),
{
    assert forall|e: nat| e < b.count && #[trigger] d2.tags[e as int] == WATCHED_UNKNOWN_TAG
        && !b.nodes[e].cell implies !(b.nodes[e].protected && b.nodes[e].initialized)
        || d2.s.lost by {
        assert(of_node(b.nodes[e]) == of_node(a.nodes[e]));
        assert(same_shape(b.nodes[e], a.nodes[e]));
    }
    assert forall|e: nat, x: nat|
        #![trigger d2.tags[e as int], b.nodes[x].ancestors.contains(e)]
        e < b.count && x < b.count && d2.tags[e as int] == WATCHED_UNKNOWN_TAG
            && b.nodes[x].ancestors.contains(e) implies d2.tags[x as int] == WATCHED_UNKNOWN_TAG by {
        assert(same_shape(b.nodes[x], a.nodes[x]));
    }
}

/// An access the code accepts keeps the invariant: it initializes a lost tag only through a
/// pointer below it, whose tag is lost too.
pub proof fn lemma_xukn_access(a: AbsState, d: XDrv, d2: XDrv, b: AbsState, p: TPtr, wr: bool)
    requires
        xrel(a, d),
        xukn_inv(a, d),
        tree_access(a, p, wr) is Ok,
        b == tree_access(a, p, wr)->Ok_0,
        tshape(a, b),
        kaccess(d.s, xtag(d, p), wr, true).0 == WATCHED_OK,
        d2.tags == d.tags,
        d2.s.lost == d.s.lost,
    ensures
        xukn_inv(b, d2),
{
    hide(kaccess);
    hide(tree_access);
    lemma_xstr_get(a, d);
    lemma_access_init_local(a, p, wr);
    assert forall|e: nat| e < b.count && #[trigger] d2.tags[e as int] == WATCHED_UNKNOWN_TAG
        && !b.nodes[e].cell implies !(b.nodes[e].protected && b.nodes[e].initialized)
        || d2.s.lost by {
        assert(same_shape(b.nodes[e], a.nodes[e]));
        assert(xtag_ok(a, d, e));
        if b.nodes[e].initialized && !a.nodes[e].initialized {
            assert(!a.nodes[eff(a, e)].main);
            assert(eff(a, e) == e);
            if !a.nodes[e].main {
                let q = p->Tag_0;
                assert(a.nodes[q].ancestors.contains(e));
                assert(d.tags[q as int] == WATCHED_UNKNOWN_TAG);
                assert(xtag(d, p) == WATCHED_UNKNOWN_TAG);
                lemma_kaccess_unknown(d.s, wr);
            }
        }
    }
    assert forall|e: nat, x: nat|
        #![trigger d2.tags[e as int], b.nodes[x].ancestors.contains(e)]
        e < b.count && x < b.count && d2.tags[e as int] == WATCHED_UNKNOWN_TAG
            && b.nodes[x].ancestors.contains(e) implies d2.tags[x as int] == WATCHED_UNKNOWN_TAG by {
        assert(same_shape(b.nodes[x], a.nodes[x]));
    }
}

/// A protector end keeps the invariant: its local tags are of the allocation's tree.
pub proof fn lemma_xukn_end(a: AbsState, d: XDrv, d2: XDrv, t: nat)
    requires
        xrel(a, d),
        xukn_inv(a, d),
        tree_end(a, t) is Ok,
        tshape(a, tree_end(a, t)->Ok_0),
        d2.tags == d.tags,
        d2.s.lost == d.s.lost,
    ensures
        xukn_inv(tree_end(a, t)->Ok_0, d2),
{
    let b = tree_end(a, t)->Ok_0;
    lemma_xstr_get(a, d);
    assert forall|e: nat| e < b.count && #[trigger] d2.tags[e as int] == WATCHED_UNKNOWN_TAG
        && !b.nodes[e].cell implies !(b.nodes[e].protected && b.nodes[e].initialized)
        || d2.s.lost by {
        assert(same_shape(b.nodes[e], a.nodes[e]));
        assert(xtag_ok(a, d, e));
        assert(eff(a, e) == e);
        if t < a.count && end_cond(a.nodes[t]) && a.nodes[t].main {
            let l = local_set(a, t);
            let f = end_foreign(a, t);
            let k = a.nodes[t].perm == Perm::Active;
            lemma_tapply_init(a, l, f, k);
            let m = tapply(a, l, f, k)->Some_0;
            assert(b == set_node(m, t, unprotect(m.nodes[t])));
            if l.contains(e) {
                lemma_ti_pair(a, t, e);
            }
        }
    }
    assert forall|e: nat, x: nat|
        #![trigger d2.tags[e as int], b.nodes[x].ancestors.contains(e)]
        e < b.count && x < b.count && d2.tags[e as int] == WATCHED_UNKNOWN_TAG
            && b.nodes[x].ancestors.contains(e) implies d2.tags[x as int] == WATCHED_UNKNOWN_TAG by {
        assert(same_shape(b.nodes[x], a.nodes[x]));
    }
}

/// The new tag of a retag keeps the invariant, if the retag's read did not give up: a lost new
/// tag is protected and initialized only when the trees are full, which sets `lost`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xukn_new_tag(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, p: TPtr, g: Retag)
    requires
        xrel(a, d),
        xukn_inv(a, d),
        root_ok(tree_new_tag(a, p, g)),
        g.covers && !new_is_cell(g) ==> xtag(d, p) != WATCHED_UNKNOWN_TAG && (xtag(d, p)
            == WATCHED_EXPOSED_TAG ==> d.s.exposed_values),
    ensures
        xukn_inv(tree_new_tag(a, p, g), xnew(ch(d.tags.len() as nat), d, p, g, xs2(d, p, g,
            ch(d.tags.len() as nat)))),
{
    hide(knb_tag);
    let n = d.tags.len() as nat;
    let c = ch(n);
    let b = tree_new_tag(a, p, g);
    let pl = xpl(d, p, g, c);
    let s2 = xs2(d, p, g, c);
    let d2 = xnew(c, d, p, g, s2);
    lemma_xstr_get(a, d);
    lemma_xhold_nb_facts(ch, a, d, p, g, 0);
    lemma_xnb_tag(d, p, g, c);
    lemma_new_tag_tree(a, p, g);
    assert(s2.lost == (d.s.lost || (pl.tree_full && g.is_protected && !pl.is_cell)));
    assert forall|e: nat| e < b.count && #[trigger] d2.tags[e as int] == WATCHED_UNKNOWN_TAG
        && !b.nodes[e].cell implies !(b.nodes[e].protected && b.nodes[e].initialized)
        || d2.s.lost by {
        if e < a.count {
            assert(b.nodes[e] == a.nodes[e]);
            assert(d2.tags[e as int] == d.tags[e as int]);
        } else {
            assert(e == n);
            if b.nodes[e].protected && b.nodes[e].initialized {
                match p {
                    TPtr::Tag(q) => {
                        assert(b.nodes[n] == new_node(a, Some(q), n, g));
                        assert(xtag_ok(a, d, q));
                    },
                    TPtr::Int => {
                        assert(b.nodes[n] == new_node(a, None, n, g));
                    },
                    TPtr::Unknown => {},
                }
                assert(g.covers && !pl.is_cell);
                lemma_xnb_picks(d, p, g, c);
                let bl = pl.below;
                let pk = pl.picked;
                let par = xtag(d, p);
                assert(par & 63u8 < 64u8) by (bit_vector);
                assert(bl < 64u8);
                assert(bl < 64u8 && pk < 64u8 ==> (bl | pk) < 64u8) by (bit_vector);
                let an = pl.anc;
                assert(an < 64u8 ==> (0x40u8 | an) != 0xFFu8) by (bit_vector);
                assert(!pl.fresh);
            }
        }
    }
    assert forall|e: nat, x: nat|
        #![trigger d2.tags[e as int], b.nodes[x].ancestors.contains(e)]
        e < b.count && x < b.count && d2.tags[e as int] == WATCHED_UNKNOWN_TAG
            && b.nodes[x].ancestors.contains(e) implies d2.tags[x as int] == WATCHED_UNKNOWN_TAG by {
        if x < a.count {
            assert(b.nodes[x] == a.nodes[x]);
            if e >= a.count {
                assert(e == n);
            } else {
                assert(d2.tags[e as int] == d.tags[e as int]);
                assert(d2.tags[x as int] == d.tags[x as int]);
            }
        } else if e != x {
            assert(x == n);
            match p {
                TPtr::Tag(q) => {
                    assert(b.nodes[n] == new_node(a, Some(q), n, g));
                    assert(a.nodes[q].ancestors.contains(e));
                    lemma_ti_pair(a, q, e);
                    assert(d2.tags[e as int] == d.tags[e as int]);
                    assert(d.tags[q as int] == WATCHED_UNKNOWN_TAG);
                },
                TPtr::Int => {
                    assert(b.nodes[n] == new_node(a, None, n, g));
                },
                TPtr::Unknown => {},
            }
        }
    }
}

/// A retag the code accepts keeps the invariant.
pub proof fn lemma_xukn_retag(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, p: TPtr, g: Retag,
    code: u8, d2: XDrv)
    requires
        xrel(a, d),
        xukn_inv(a, d),
        xstep(ch, d, TEv::Retag(p, g), code, d2),
        tree_step(a, TEv::Retag(p, g)) is Ok,
        code == WATCHED_OK,
    ensures
        xukn_inv(tree_step(a, TEv::Retag(p, g))->Ok_0, d2),
{
    hide(kaccess);
    hide(knb_state);
    hide(tree_access);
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
    lemma_xstr_get(a, d);
    if rd {
        assert(tree_access(a, p, false) is Ok);
        assert(kaccess(d.s, tag, false, true).0 == WATCHED_OK);
        lemma_klost_keep(d.s, tag, false, true, true);
        lemma_access_tshape(a, p, false);
        lemma_xukn_access(a, d, d1, a1, p, false);
        lemma_access_ti(a, p, false);
        lemma_root_access(a, p, false);
        lemma_kaccess_kshape(d.s, tag, false, true);
        lemma_xrel_shape(a, d, a1, s1);
        lemma_kaccess_unknown(d.s, false);
        assert(s1.exposed_values == d.s.exposed_values);
    } else {
        assert(d1 == d);
    }
    assert(xtag(d1, p) == tag);
    lemma_root_step(a, TEv::Retag(p, g));
    assert(tree_step(a, TEv::Retag(p, g))->Ok_0 == tree_new_tag(a1, p, g));
    assert(d2 == xnew(ch(n), d1, p, g, xs2(d1, p, g, ch(n))));
    lemma_xukn_new_tag(ch, a1, d1, p, g);
}

/// One event the code accepts keeps the invariant on lost tags.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xukn_step(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, ev: TEv, code: u8,
    d2: XDrv)
    requires
        xrel(a, d),
        xukn_inv(a, d),
        xstep(ch, d, ev, code, d2),
        tree_step(a, ev) is Ok,
        code == WATCHED_OK,
    ensures
        xukn_inv(tree_step(a, ev)->Ok_0, d2),
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(kexpose);
    hide(knb_state);
    hide(tree_access);
    lemma_xstr_get(a, d);
    lemma_klost(d.s);
    let b = tree_step(a, ev)->Ok_0;
    lemma_step_ti(a, ev);
    match ev {
        TEv::Access(p, wr) => {
            lemma_klost_keep(d.s, xtag(d, p), wr, true, true);
            lemma_access_init_local(a, p, wr);
            lemma_access_tshape(a, p, wr);
            lemma_xukn_access(a, d, d2, b, p, wr);
        },
        TEv::Dealloc(p) => {
            assert(tree_access(a, p, true) is Ok);
            assert(b == tree_access(a, p, true)->Ok_0);
            assert(kaccess(d.s, xtag(d, p), true, true).0 == WATCHED_OK) by {
                reveal(kdealloc);
            }
            assert(kdealloc(d.s, xtag(d, p), true).1 == kaccess(d.s, xtag(d, p), true, true).1) by {
                reveal(kdealloc);
            }
            lemma_klost_keep(d.s, xtag(d, p), true, true, true);
            lemma_access_init_local(a, p, true);
            lemma_access_tshape(a, p, true);
            lemma_xukn_access(a, d, d2, b, p, true);
        },
        TEv::Expose(p) => {
            lemma_klost_keep(d.s, xtag(d, p), false, true, true);
            lemma_expose_ti_step(a, p);
            assert(b.count == a.count && forall|t: nat| t < a.count ==> of_node(#[trigger] b.nodes[
                t]) == of_node(a.nodes[t]) && same_shape(b.nodes[t], a.nodes[t])) by {
                match p {
                    TPtr::Tag(e) => {
                        if e < a.count {
                            lemma_main_sets(a, e, e);
                        }
                    },
                    _ => {},
                }
            }
            lemma_xukn_same(a, d, b, d2);
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_klost_keep(d.s, d.tags[t as int], false, true, true);
                lemma_end_tshape(a, t);
                lemma_xukn_end(a, d, d2, t);
            } else {
                assert(b == a);
                assert(d2 == d);
            }
        },
        TEv::Retag(p, g) => {
            lemma_xukn_retag(ch, a, d, p, g, code, d2);
        },
    }
}

/// Every event keeps the slot-holding invariant.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xhold_step(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, ev: TEv, code: u8,
    d2: XDrv, y: Option<nat>, tt: Option<nat>)
    requires
        xrel(a, d),
        xstep(ch, d, ev, code, d2),
        tree_step(a, ev) is Ok,
        xtargets(ch, y, tt),
        xhold_inv(a, d, y, tt),
    ensures
        xhold_inv(tree_step(a, ev)->Ok_0, d2, y, tt),
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(kexpose);
    hide(knb_state);
    hide(tree_access);
    lemma_xstr_get(a, d);
    let b = tree_step(a, ev)->Ok_0;
    lemma_step_ti(a, ev);
    match ev {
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
                lemma_access_init_local(a, p, false);
                lemma_kshape_j(d.s, s1, 0);
                lemma_kshape_j(d.s, s1, 1);
                assert(xhold_inv(a1, d1, y, tt)) by {
                    if y is Some && y->Some_0 < a1.count {
                        assert(same_shape(a1.nodes[y->Some_0], a.nodes[y->Some_0]));
                    }
                    if tt is Some && tt->Some_0 < a1.count {
                        assert(same_shape(a1.nodes[tt->Some_0], a.nodes[tt->Some_0]));
                    }
                }
            } else {
                assert(d1 == d);
            }
            lemma_root_step(a, ev);
            assert(b == tree_new_tag(a1, p, g));
            assert(d2 == xnew(ch(n), d1, p, g, xs2(d1, p, g, ch(n))));
            lemma_xhold_new_tag(ch, a1, d1, p, g, y, tt);
        },
        _ => {
            // The slots, the tags and the places are kept; protection is only lost.
            let s2 = d2.s;
            match ev {
                TEv::Access(p, wr) => {
                    lemma_kaccess_kshape(d.s, xtag(d, p), wr, true);
                    lemma_access_tshape(a, p, wr);
                },
                TEv::Dealloc(p) => {
                    lemma_kdealloc_kshape(d.s, xtag(d, p), true);
                    assert(tree_access(a, p, true) is Ok);
                    lemma_access_tshape(a, p, true);
                },
                TEv::EndProt(t) => {
                    if t < d.tags.len() {
                        lemma_kend_kshape(d.s, d.tags[t as int]);
                        lemma_end_tshape(a, t);
                    } else {
                        assert(b == a);
                        assert(d2 == d);
                        lemma_kshape_refl(d.s);
                        lemma_tshape_refl(a);
                    }
                },
                TEv::Expose(p) => {
                    lemma_kexpose_cases_eq(d.s, xtag(d, p), 0);
                    lemma_kexpose_cases_eq(d.s, xtag(d, p), 1);
                    lemma_expose_ti_step(a, p);
                    assert(b.count == a.count && forall|t: nat| t < a.count ==> same_shape(
                        #[trigger] b.nodes[t], a.nodes[t])) by {
                        match p {
                            TPtr::Tag(e) => {
                                if e < a.count {
                                    lemma_main_sets(a, e, e);
                                }
                            },
                            _ => {},
                        }
                    }
                },
                _ => {},
            }
            if !(ev is Expose) {
                lemma_kshape_j(d.s, s2, 0);
                lemma_kshape_j(d.s, s2, 1);
            }
            assert(d2.tags == d.tags && d2.hold == d.hold);
            assert(b.count == a.count);
            if tt is Some && tt->Some_0 < a.count && b.nodes[tt->Some_0].protected {
                lemma_unprotected_step_contra(a, ev, tt->Some_0);
            }
            if y is Some && y->Some_0 < a.count {
                assert(same_shape(b.nodes[y->Some_0], a.nodes[y->Some_0]));
            }
            if tt is Some && tt->Some_0 < a.count {
                assert(same_shape(b.nodes[tt->Some_0], a.nodes[tt->Some_0]));
            }
        },
    }
}

/// Protection is only lost (the contrapositive of `lemma_unprotected_step`).
pub proof fn lemma_unprotected_step_contra(a: AbsState, ev: TEv, x: nat)
    requires
        ti(a),
        tree_step(a, ev) is Ok,
        x < a.count,
        tree_step(a, ev)->Ok_0.nodes[x].protected,
    ensures
        a.nodes[x].protected,
{
    if !a.nodes[x].protected {
        lemma_unprotected_step(a, ev, x);
    }
}

// =============================================================================================
// The run
// =============================================================================================

pub proof fn lemma_xukn_init(d: XDrv)
    requires
        xinit(d),
    ensures
        xukn_inv(tree_init(), d),
{
}

/// On a prefix the tree and the code accept, `W` and `T` hold their targets and the code's lost
/// tags are as `xukn_inv` says.
pub proof fn lemma_xrun_holds(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    k: nat, y: Option<nat>, tt: Option<nat>)
    requires
        xtrace(ch, evs, tr, codes),
        k <= evs.len(),
        tree_ok(evs.take(k as int)),
        forall|m: int| 0 <= m < k ==> #[trigger] codes[m] == WATCHED_OK,
        xtargets(ch, y, tt),
        y is Some ==> y->Some_0 != 0,
        tt is Some ==> tt->Some_0 != 0,
    ensures
        xhold_inv(tree_run(evs.take(k as int))->Ok_0, tr[k as int], y, tt),
        xukn_inv(tree_run(evs.take(k as int))->Ok_0, tr[k as int]),
    decreases k,
{
    if k == 0 {
        assert(evs.take(0) =~= Seq::<TEv>::empty());
        lemma_xhold_init(tr[0], y, tt);
        lemma_xukn_init(tr[0]);
    } else {
        let cur = evs.take(k as int);
        let pre = evs.take(k - 1);
        assert(cur.drop_last() =~= pre);
        assert(cur.last() == evs[k - 1]);
        lemma_tree_prefix(cur);
        lemma_xrun_holds(ch, evs, tr, codes, (k - 1) as nat, y, tt);
        theorem_kstruct(ch, evs, tr, codes, (k - 1) as nat);
        let j = (k - 1) as int;
        assert(xstep(ch, tr[j], evs[j], codes[j], tr[j + 1]));
        assert(j + 1 == k as int);
        assert(codes[j] == WATCHED_OK);
        lemma_xhold_step(ch, tree_run(pre)->Ok_0, tr[j], evs[j], codes[j], tr[k as int], y, tt);
        lemma_xukn_step(ch, tree_run(pre)->Ok_0, tr[j], evs[j], codes[j], tr[k as int]);
    }
}

/// The code tags of existing tags never change.
pub proof fn lemma_xstep_tags(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv, code: u8, d2: XDrv, e: int)
    requires
        xstep(ch, d, ev, code, d2),
        d.hold.len() == 6,
        0 <= e < d.tags.len(),
    ensures
        e < d2.tags.len(),
        d2.tags[e] == d.tags[e],
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(kexpose);
    hide(knb_state);
    match ev {
        TEv::Retag(p, g) => {
            let tag = xtag(d, p);
            let rd = if g.covers && !new_is_cell(g) {
                kaccess(d.s, tag, false, true)
            } else {
                (WATCHED_OK, d.s)
            };
            let n = d.tags.len() as nat;
            lemma_xnew_parts(ch(n), XDrv { s: rd.1, ..d }, p, g, knb_state(rd.1, tag, true,
                g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, g.is_strong, ch(n),
                true));
        },
        _ => {},
    }
}

/// `W` exact from event `m0` on, as long as no protector end of another tag changes `y`.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_xrun_wexact(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    k: nat, m0: nat, y: nat, tt: Option<nat>)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        m0 <= k <= evs.len(),
        tree_ok(evs.take(k as int)),
        forall|m: int| 0 <= m < k ==> #[trigger] codes[m] == WATCHED_OK,
        xtargets(ch, Some(y), tt),
        y != 0,
        tt is Some ==> tt->Some_0 != 0,
        xexact(tree_run(evs.take(m0 as int))->Ok_0, tr[m0 as int], 0),
        xwhold(tr[m0 as int], y),
        forall|m: int|
            m0 <= m < k && #[trigger] evs[m] is EndProt && evs[m]->EndProt_0 != y ==> of_node(
                xend_mid(tree_run(evs.take(m))->Ok_0, evs[m]->EndProt_0).nodes[y]) == of_node(
                tree_run(evs.take(m))->Ok_0.nodes[y]),
    ensures
        xexact(tree_run(evs.take(k as int))->Ok_0, tr[k as int], 0),
        xwhold(tr[k as int], y),
    decreases k - m0,
{
    if k > m0 {
        let cur = evs.take(k as int);
        let pre = evs.take(k - 1);
        assert(cur.drop_last() =~= pre);
        assert(cur.last() == evs[k - 1]);
        lemma_tree_prefix(cur);
        lemma_xrun_wexact(ch, evs, tr, codes, (k - 1) as nat, m0, y, tt);
        let j = (k - 1) as int;
        let a = tree_run(pre)->Ok_0;
        let d = tr[j];
        theorem_kstruct(ch, evs, tr, codes, (k - 1) as nat);
        let pend = theorem_kperm(ch, evs, tr, codes, (k - 1) as nat);
        theorem_facts(pre);
        theorem_fact3(pre);
        assert(xstep(ch, tr[j], evs[j], codes[j], tr[j + 1]));
        assert(j + 1 == k as int);
        assert(codes[j] == WATCHED_OK);
        if !(evs[j] is EndProt) {
            lemma_xpend_zero(evs, tr, j, pend);
        }
        lemma_xstr_get(a, d);
        assert(xslot_ok(a, d, 0));
        // `y`'s end is applied: `W` holds it.
        if evs[j] is EndProt && evs[j]->EndProt_0 == y {
            let c = d.tags[y as int];
            let an = kslot(d.s, 0).anc;
            assert(an < 64 ==> 0x40u8 <= (0x40u8 | an) && (0x40u8 | an) < 0x80u8) by (bit_vector);
            let i = lemma_kend_own(a, d, y);
            assert(xinj(d, 0, i));
            lemma_kend_plan_own(d.s, c, i);
            assert(xend_applied(d, y));
        }
        assert(xkeeps(a, d, evs[j], 0));
        lemma_xexact_step(ch, a, d, pend, evs[j], codes[j], tr[k as int]);
        // `W` keeps `y`.
        lemma_xrun_holds(ch, evs, tr, codes, k, Some(y), tt);
        lemma_xstep_tags(ch, d, evs[j], codes[j], tr[k as int], y as int);
        let b = tree_run(cur)->Ok_0;
        lemma_count_grows(evs, j, k as int);
        assert(b == tree_step(a, evs[j])->Ok_0);
        lemma_step_shape_cell(a, evs[j], y);
        let an = kslot(d.s, 0).anc;
        assert(an < 64 ==> (0x40u8 | an) != 0xFFu8) by (bit_vector);
        assert(d.tags[y as int] != WATCHED_UNKNOWN_TAG);
        assert(tr[k as int].tags[y as int] != WATCHED_UNKNOWN_TAG);
        assert(y < b.count);
        assert(!b.nodes[y].cell);
    }
}

/// A tag's `cell` flag never changes.
pub proof fn lemma_step_shape_cell(a: AbsState, ev: TEv, y: nat)
    requires
        ti(a),
        tree_step(a, ev) is Ok,
        y < a.count,
    ensures
        tree_step(a, ev)->Ok_0.nodes[y].cell == a.nodes[y].cell,
{
    hide(tree_access);
    let b = tree_step(a, ev)->Ok_0;
    match ev {
        TEv::Access(p, wr) => {
            lemma_access_tshape(a, p, wr);
            assert(same_shape(b.nodes[y], a.nodes[y]));
        },
        TEv::Dealloc(p) => {
            assert(tree_access(a, p, true) is Ok);
            assert(b == tree_access(a, p, true)->Ok_0);
            lemma_access_tshape(a, p, true);
            assert(same_shape(b.nodes[y], a.nodes[y]));
        },
        TEv::EndProt(t) => {
            lemma_end_tshape(a, t);
            assert(same_shape(b.nodes[y], a.nodes[y]));
        },
        TEv::Expose(p) => {
            match p {
                TPtr::Tag(e) => {
                    if e < a.count {
                        lemma_main_sets(a, e, e);
                    }
                },
                _ => {},
            }
        },
        TEv::Retag(p, g) => {
            let rd = g.covers && !new_is_cell(g);
            let c = if rd {
                tree_access(a, p, false)->Ok_0
            } else {
                a
            };
            if rd {
                assert(tree_access(a, p, false) is Ok);
                lemma_access_tshape(a, p, false);
                lemma_access_ti(a, p, false);
                assert(same_shape(c.nodes[y], a.nodes[y]));
            }
            assert(b == tree_new_tag(c, p, g));
            lemma_new_tag_tree(c, p, g);
        },
    }
}

/// The start of `W`'s exactness: the retag that creates `y` (and fills `W`, if the code knows `y`).
pub proof fn lemma_xstart_create(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, c: nat, y: nat, tt: Option<nat>)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        c < evs.len(),
        tree_ok(evs.take(c as int + 1)),
        forall|m: int| 0 <= m <= c ==> #[trigger] codes[m] == WATCHED_OK,
        xtargets(ch, Some(y), tt),
        y != 0,
        tt is Some ==> tt->Some_0 != 0,
        tree_run(evs.take(c as int))->Ok_0.count == y,
        y < tree_run(evs.take(c as int + 1))->Ok_0.count,
        !tree_run(evs.take(c as int + 1))->Ok_0.nodes[y].cell,
        tr[c as int + 1].tags[y as int] != WATCHED_UNKNOWN_TAG,
    ensures
        xexact(tree_run(evs.take(c as int + 1))->Ok_0, tr[c as int + 1], 0),
        xwhold(tr[c as int + 1], y),
{
    let cur = evs.take(c as int + 1);
    let pre = evs.take(c as int);
    assert(cur.drop_last() =~= pre);
    assert(cur.last() == evs[c as int]);
    lemma_tree_prefix(cur);
    let a = tree_run(pre)->Ok_0;
    let d = tr[c as int];
    lemma_xrun_holds(ch, evs, tr, codes, c, Some(y), tt);
    lemma_xrun_holds(ch, evs, tr, codes, (c + 1) as nat, Some(y), tt);
    theorem_kstruct(ch, evs, tr, codes, c);
    let pend = theorem_kperm(ch, evs, tr, codes, c);
    theorem_facts(pre);
    theorem_fact3(pre);
    assert(xstep(ch, tr[c as int], evs[c as int], codes[c as int], tr[c as int + 1]));
    if !(evs[c as int] is EndProt) {
        lemma_xpend_zero(evs, tr, c as int, pend);
    }
    lemma_xexact_step(ch, a, d, pend, evs[c as int], codes[c as int], tr[c as int + 1]);
    lemma_xstr_get(a, d);
    if kslot(d.s, 0).chosen {
        assert(xslot_ok(a, d, 0));
    }
}

/// The start of `W`'s exactness: the end of `T`'s protector that last changes `y`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xstart_tend(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, y: nat, t: nat)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        m < evs.len(),
        tree_ok(evs.take(m as int + 1)),
        forall|i: int| 0 <= i <= m ==> #[trigger] codes[i] == WATCHED_OK,
        xtargets(ch, Some(y), Some(t)),
        y != 0,
        t != 0,
        y != t,
        evs[m as int] == TEv::EndProt(t),
        ({
            let a = tree_run(evs.take(m as int))->Ok_0;
            &&& y < a.count && t < a.count
            &&& !a.nodes[y].cell
            &&& tr[m as int].tags[y as int] != WATCHED_UNKNOWN_TAG
            &&& end_cond(a.nodes[t]) && a.nodes[t].main
            &&& of_node(xend_mid(a, t).nodes[y]) != of_node(a.nodes[y])
        }),
    ensures
        xexact(tree_run(evs.take(m as int + 1))->Ok_0, tr[m as int + 1], 0),
        xwhold(tr[m as int + 1], y),
{
    let cur = evs.take(m as int + 1);
    let pre = evs.take(m as int);
    assert(cur.drop_last() =~= pre);
    assert(cur.last() == evs[m as int]);
    lemma_tree_prefix(cur);
    let a = tree_run(pre)->Ok_0;
    let d = tr[m as int];
    lemma_xrun_holds(ch, evs, tr, codes, m, Some(y), Some(t));
    theorem_kstruct(ch, evs, tr, codes, m);
    let pend = theorem_kperm(ch, evs, tr, codes, m);
    theorem_facts(pre);
    theorem_fact3(pre);
    assert(xstep(ch, tr[m as int], evs[m as int], codes[m as int], tr[m as int + 1]));
    lemma_xstr_get(a, d);
    // `T` holds `t`, which the code knows: it is a tag of the allocation's tree.
    assert(xtag_ok(a, d, t));
    assert(d.tags[t as int] != WATCHED_UNKNOWN_TAG);
    assert(xthold(d, t));
    assert(xwhold(d, y));
    assert(xslot_ok(a, d, 1));
    let c = d.tags[t as int];
    let an = kslot(d.s, 1).anc;
    assert(an < 64 ==> 0x40u8 <= (0x40u8 | an) && (0x40u8 | an) < 0x80u8) by (bit_vector);
    let i = lemma_kend_own(a, d, t);
    assert(xinj(d, 1, i));
    assert(i == 1);
    assert(tree_step(a, evs[m as int]) is Ok);
    assert(tree_end(a, t) is Ok);
    assert(!kgiveup(kend(d.s, c).0));
    lemma_xexact_t_change(a, d, pend, t, 1, 0);
    lemma_xrun_holds(ch, evs, tr, codes, (m + 1) as nat, Some(y), Some(t));
    lemma_xstep_tags(ch, d, evs[m as int], codes[m as int], tr[m as int + 1], y as int);
    let b = tree_run(cur)->Ok_0;
    assert(b == tree_step(a, evs[m as int])->Ok_0);
    lemma_step_shape_cell(a, evs[m as int], y);
    lemma_count_grows(evs, m as int, m as int + 1);
}

} // verus!
