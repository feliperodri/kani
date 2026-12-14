// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Part E, phase 4 (continued): the instance that reports a failure. Its exposure slots hold the
//! first exposed tags, so that its run exists (an exposure of a tag no slot holds is assumed away
//! unless every exposure slot is exposed); which tags the code loses does not depend on the
//! choices (`xsh`, the code's bookkeeping of lost tags and trees, from the events alone).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, cand_fn, unprotect_fn, slot_empty_fn, WATCHED_OK,
    WATCHED_EXPOSED_TAG, WATCHED_UNKNOWN_TAG, WATCHED_OTHER_TAG, WATCHED_NOT_EXPOSED,
    WATCHED_UNKNOWN_WILDCARD, WATCHED_UNKNOWN_MANY_EXPOSED, WATCHED_UNKNOWN_EXPOSED,
    WATCHED_UNKNOWN, WATCHED_PROTECTED_DEALLOC, WATCHED_MAX_TREES, WATCHED_ROOT_TAG,
};
use crate::watched_compose::{slot_perm, slot_node, slot_ok, kind_of};
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kwild::*;
use crate::watched_kperm::*;
use crate::watched_kalarm::*;
use crate::watched_kcomplete::*;
use crate::watched_kcompose::{kpick, lemma_m6_bit6};
use crate::watched_compose::{no_int, no_int_ev};
use crate::watched_knoexp::lemma_xwexact_at_r;

verus! {

// =============================================================================================
// The lost tags and the trees, from the events alone
// =============================================================================================

/// The code's bookkeeping that no choice changes: which tags it lost, how many wildcard trees it
/// made, whether it lost a protected reference.
pub struct XSh {
    pub ukn: Seq<bool>,
    pub tc: nat,
    pub lost: bool,
}

pub open spec fn xsh_step(sh: XSh, ev0: bool, e: TEv) -> XSh {
    match e {
        TEv::Retag(p, g) => {
            let parent_ukn = match p {
                TPtr::Tag(q) => q < sh.ukn.len() && sh.ukn[q as int],
                TPtr::Int => false,
                TPtr::Unknown => true,
            };
            let wild = p is Int;
            let is_cell = new_is_cell(g);
            let new_tree = ev0 && wild;
            let tree_full = new_tree && sh.tc >= 13;
            let unknown = (!wild && parent_ukn) || (wild && !ev0);
            let fresh = !unknown && !is_cell && !tree_full;
            let grow = new_tree && fresh;
            let adds = match p {
                TPtr::Tag(q) => q < sh.ukn.len(),
                TPtr::Int => !is_cell,
                TPtr::Unknown => false,
            };
            XSh {
                ukn: if adds {
                    sh.ukn.push(unknown || (is_cell && wild) || tree_full)
                } else {
                    sh.ukn
                },
                tc: if grow { sh.tc + 1 } else { sh.tc },
                lost: sh.lost || (tree_full && g.is_protected && !is_cell),
            }
        },
        _ => sh,
    }
}

pub open spec fn xsh_run(ev0: bool, evs: Seq<TEv>) -> XSh
    decreases evs.len(),
{
    if evs.len() == 0 {
        XSh { ukn: seq![false], tc: 0, lost: false }
    } else {
        xsh_step(xsh_run(ev0, evs.drop_last()), ev0, evs.last())
    }
}

/// The code's state agrees with the bookkeeping.
pub open spec fn xsh_ok(sh: XSh, d: XDrv, ev0: bool) -> bool {
    &&& d.tags.len() == sh.ukn.len()
    &&& forall|e: int| 0 <= e < d.tags.len() ==> (#[trigger] d.tags[e] == WATCHED_UNKNOWN_TAG)
        == sh.ukn[e]
    &&& d.s.tree_count == sh.tc
    &&& d.s.lost == sh.lost
    &&& d.s.exposed_values == ev0
}

/// A retag's new tag is lost exactly as the bookkeeping says, and the trees and `lost` follow it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xsh_new_tag(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, p: TPtr, g: Retag,
    sh: XSh, ev0: bool)
    requires
        xrel(a, d),
        xsh_ok(sh, d, ev0),
    ensures
        xsh_ok(xsh_step(sh, ev0, TEv::Retag(p, g)), xnew(ch(d.tags.len() as nat), d, p, g, xs2(d,
            p, g, ch(d.tags.len() as nat))), ev0),
{
    hide(knb_tag);
    let n = d.tags.len() as nat;
    let c = ch(n);
    let pl = xpl(d, p, g, c);
    let s2 = xs2(d, p, g, c);
    let d2 = xnew(c, d, p, g, s2);
    let sh2 = xsh_step(sh, ev0, TEv::Retag(p, g));
    lemma_xstr_get(a, d);
    lemma_xnew_parts(c, d, p, g, s2);
    lemma_xnb_tag(d, p, g, c);
    lemma_xnb_picks(d, p, g, c);
    lemma_xnb_state(d, p, g, c, 0);
    assert(s2.lost == (d.s.lost || (pl.tree_full && g.is_protected && !pl.is_cell)));
    let par = xtag(d, p);
    // The plan's view of the parent is the bookkeeping's.
    match p {
        TPtr::Tag(q) => {
            if q < d.tags.len() {
                assert(xtag_ok(a, d, q));
                assert(par <= 0xCDu8 || par == WATCHED_UNKNOWN_TAG);
            }
        },
        _ => {},
    }
    assert(!pl.other);
    assert(pl.wild == (p is Int));
    assert(pl.is_cell == new_is_cell(g));
    if xadds(d, p, g) {
        let c2 = xc2(d, p, g, c);
        assert(d2.tags == d.tags.push(c2));
        // A tag the plan keeps is not the unknown tag.
        if pl.fresh && (pl.picked != 0u8 || !pl.is_cell) {
            let bl = pl.below;
            let pk = pl.picked;
            assert(par & 63u8 < 64u8) by (bit_vector);
            assert(bl < 64u8 && pk < 64u8 ==> (bl | pk) < 64u8) by (bit_vector);
            let an = pl.anc;
            assert(an < 64u8 ==> (0x40u8 | an) != 0xFFu8) by (bit_vector);
            let tr2 = pl.tree;
            assert(((0xC0u8 + (tr2 % 14)) as u8) != 0xFFu8) by (bit_vector);
        } else if !pl.unknown && !pl.tree_full && pl.is_cell && !pl.wild {
            assert(par <= 0xCDu8);
            lemma_kcell_tag(d.s, par);
        }
        assert forall|e: int| 0 <= e < d2.tags.len() implies (#[trigger] d2.tags[e]
            == WATCHED_UNKNOWN_TAG) == sh2.ukn[e] by {
            if e < d.tags.len() {
                assert(d2.tags[e] == d.tags[e]);
            }
        }
    } else {
        assert(d2.tags == d.tags);
    }
}

/// Every event keeps the code's state and the bookkeeping in agreement.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xsh_step(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, ev: TEv, code: u8,
    d2: XDrv, sh: XSh, ev0: bool)
    requires
        xrel(a, d),
        xstep(ch, d, ev, code, d2),
        tree_step(a, ev) is Ok,
        xsh_ok(sh, d, ev0),
    ensures
        xsh_ok(xsh_step(sh, ev0, ev), d2, ev0),
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(kexpose);
    hide(knb_state);
    hide(tree_access);
    lemma_xstr_get(a, d);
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
                lemma_klost_keep(d.s, tag, false, true, true);
            } else {
                assert(d1 == d);
            }
            assert(xtag(d1, p) == tag);
            assert(d2 == xnew(ch(n), d1, p, g, xs2(d1, p, g, ch(n))));
            lemma_xsh_new_tag(ch, a1, d1, p, g, sh, ev0);
        },
        TEv::Access(p, wr) => {
            lemma_kaccess_kshape(d.s, xtag(d, p), wr, true);
            lemma_klost_keep(d.s, xtag(d, p), wr, true, true);
        },
        TEv::Dealloc(p) => {
            lemma_kdealloc_kshape(d.s, xtag(d, p), true);
            lemma_klost_keep(d.s, xtag(d, p), true, true, true);
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_kend_kshape(d.s, d.tags[t as int]);
                lemma_klost_keep(d.s, d.tags[t as int], false, true, true);
            }
        },
        TEv::Expose(p) => {
            lemma_klost_keep(d.s, xtag(d, p), false, true, true);
            assert(kexpose(d.s, xtag(d, p), true).1.tree_count == d.s.tree_count
                && kexpose(d.s, xtag(d, p), true).1.exposed_values == d.s.exposed_values) by {
                reveal(kexpose);
            }
        },
    }
}

/// On every prefix the tree accepts, the code's lost tags, trees and `lost` are the
/// bookkeeping's, whatever the choices.
pub proof fn theorem_xsh(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    k: nat)
    requires
        xtrace(ch, evs, tr, codes),
        k <= evs.len(),
        tree_ok(evs.take(k as int)),
    ensures
        xsh_ok(xsh_run(tr[0].s.exposed_values, evs.take(k as int)), tr[k as int],
            tr[0].s.exposed_values),
    decreases k,
{
    let ev0 = tr[0].s.exposed_values;
    if k == 0 {
        assert(evs.take(0) =~= Seq::<TEv>::empty());
        assert(tr[0].tags == seq![WATCHED_ROOT_TAG]);
    } else {
        let cur = evs.take(k as int);
        let pre = evs.take(k - 1);
        assert(cur.drop_last() =~= pre);
        assert(cur.last() == evs[k - 1]);
        lemma_tree_prefix(cur);
        theorem_xsh(ch, evs, tr, codes, (k - 1) as nat);
        theorem_kstruct(ch, evs, tr, codes, (k - 1) as nat);
        let j = (k - 1) as int;
        assert(xstep(ch, tr[j], evs[j], codes[j], tr[j + 1]));
        assert(j + 1 == k as int);
        lemma_xsh_step(ch, tree_run(pre)->Ok_0, tr[j], evs[j], codes[j], tr[k as int], xsh_run(ev0,
            pre), ev0);
    }
}

// =============================================================================================
// The exposed tags, in the order of their first exposure
// =============================================================================================

/// The tags `el` admits, in the order the events first expose them.
pub open spec fn xexp_list(evs: Seq<TEv>, m: nat, el: spec_fn(nat) -> bool) -> Seq<nat>
    decreases m,
{
    if m == 0 {
        Seq::empty()
    } else {
        let l = xexp_list(evs, (m - 1) as nat, el);
        let a = tree_run(evs.take(m - 1))->Ok_0;
        match evs[m - 1] {
            TEv::Expose(TPtr::Tag(e)) => if e < a.count && el(e) && !l.contains(e) {
                l.push(e)
            } else {
                l
            },
            _ => l,
        }
    }
}

/// Exposure is never undone.
pub proof fn lemma_exposed_step(a: AbsState, ev: TEv, x: nat)
    requires
        ti(a),
        tree_step(a, ev) is Ok,
        x < a.count,
        a.nodes[x].exposed,
    ensures
        x < tree_step(a, ev)->Ok_0.count,
        tree_step(a, ev)->Ok_0.nodes[x].exposed,
{
    hide(tree_access);
    let b = tree_step(a, ev)->Ok_0;
    match ev {
        TEv::Access(p, wr) => {
            lemma_access_tshape(a, p, wr);
            assert(same_shape(b.nodes[x], a.nodes[x]));
        },
        TEv::Dealloc(p) => {
            assert(tree_access(a, p, true) is Ok);
            assert(b == tree_access(a, p, true)->Ok_0);
            lemma_access_tshape(a, p, true);
            assert(same_shape(b.nodes[x], a.nodes[x]));
        },
        TEv::EndProt(t) => {
            lemma_end_tshape(a, t);
            assert(same_shape(b.nodes[x], a.nodes[x]));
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
                assert(same_shape(c.nodes[x], a.nodes[x]));
            }
            assert(b == tree_new_tag(c, p, g));
            lemma_new_tag_tree(c, p, g);
        },
    }
}

/// An exposed tag stays exposed along an accepted run.
pub proof fn lemma_exposed_run(evs: Seq<TEv>, m1: nat, m2: nat, x: nat)
    requires
        m1 <= m2 <= evs.len(),
        tree_ok(evs.take(m2 as int)),
        x < tree_run(evs.take(m1 as int))->Ok_0.count,
        tree_run(evs.take(m1 as int))->Ok_0.nodes[x].exposed,
    ensures
        x < tree_run(evs.take(m2 as int))->Ok_0.count,
        tree_run(evs.take(m2 as int))->Ok_0.nodes[x].exposed,
    decreases m2 - m1,
{
    if m2 > m1 {
        let cur = evs.take(m2 as int);
        let pre = evs.take(m2 - 1);
        assert(cur.drop_last() =~= pre);
        assert(cur.last() == evs[m2 - 1]);
        lemma_tree_prefix(cur);
        lemma_exposed_run(evs, m1, (m2 - 1) as nat, x);
        lemma_ti_run(pre);
        lemma_exposed_step(tree_run(pre)->Ok_0, evs[m2 - 1], x);
    }
}

/// The list grows by appending.
pub proof fn lemma_xexp_list_prefix(evs: Seq<TEv>, m: nat, m2: nat, el: spec_fn(nat) -> bool)
    requires
        m <= m2,
    ensures
        xexp_list(evs, m, el).len() <= xexp_list(evs, m2, el).len(),
        xexp_list(evs, m2, el).take(xexp_list(evs, m, el).len() as int) == xexp_list(evs, m, el),
    decreases m2 - m,
{
    if m2 > m {
        lemma_xexp_list_prefix(evs, m, (m2 - 1) as nat, el);
        let l1 = xexp_list(evs, m, el);
        let l2 = xexp_list(evs, (m2 - 1) as nat, el);
        let l3 = xexp_list(evs, m2, el);
        assert(l3 == l2 || l3 == l2.push(l3.last()));
        assert(l3.take(l1.len() as int) =~= l2.take(l1.len() as int));
    } else {
        assert(xexp_list(evs, m, el).take(xexp_list(evs, m, el).len() as int) =~= xexp_list(evs,
            m, el));
    }
}

/// The list has no repetition, admits only tags `el` admits, and holds only tags exposed so far.
pub proof fn lemma_xexp_list_props(evs: Seq<TEv>, m: nat, el: spec_fn(nat) -> bool)
    requires
        m <= evs.len(),
        tree_ok(evs.take(m as int)),
    ensures
        xexp_list(evs, m, el).no_duplicates(),
        forall|i: int| 0 <= i < xexp_list(evs, m, el).len() ==> el(#[trigger] xexp_list(evs, m,
            el)[i]),
        forall|i: int|
            0 <= i < xexp_list(evs, m, el).len() ==> #[trigger] xexp_list(evs, m, el)[i]
                < tree_run(evs.take(m as int))->Ok_0.count && tree_run(evs.take(
                m as int))->Ok_0.nodes[xexp_list(evs, m, el)[i]].exposed,
    decreases m,
{
    if m > 0 {
        let cur = evs.take(m as int);
        let pre = evs.take(m - 1);
        assert(cur.drop_last() =~= pre);
        assert(cur.last() == evs[m - 1]);
        lemma_tree_prefix(cur);
        lemma_xexp_list_props(evs, (m - 1) as nat, el);
        let l = xexp_list(evs, (m - 1) as nat, el);
        let l2 = xexp_list(evs, m, el);
        let a = tree_run(pre)->Ok_0;
        let b = tree_run(cur)->Ok_0;
        lemma_ti_run(pre);
        assert forall|i: int| 0 <= i < l.len() implies l[i] < b.count && b.nodes[l[i]].exposed by {
            lemma_exposed_step(a, evs[m - 1], l[i]);
        }
        match evs[m - 1] {
            TEv::Expose(TPtr::Tag(e)) => {
                if e < a.count && el(e) && !l.contains(e) {
                    let x = e;
                    assert(l2 == l.push(x));
                    assert(b == tree_step(a, evs[m - 1])->Ok_0);
                    assert(b.nodes[x].exposed);
                    assert(l2.no_duplicates()) by {
                        assert forall|i: int, i2: int| 0 <= i < l2.len() && 0 <= i2 < l2.len()
                            && i != i2 implies l2[i] != l2[i2] by {
                            if i == l.len() as int {
                                assert(l2[i2] == l[i2]);
                                assert(l.contains(l[i2]));
                            } else if i2 == l.len() as int {
                                assert(l2[i] == l[i]);
                                assert(l.contains(l[i]));
                            } else {
                                assert(l2[i] == l[i] && l2[i2] == l[i2]);
                            }
                        }
                    }
                }
            },
            _ => {},
        }
    }
}

/// An exposure of a tag `el` admits puts it in the list.
pub proof fn lemma_xexp_list_has(evs: Seq<TEv>, m: nat, el: spec_fn(nat) -> bool, e: nat)
    requires
        m < evs.len(),
        evs[m as int] == TEv::Expose(TPtr::Tag(e)),
        e < tree_run(evs.take(m as int))->Ok_0.count,
        el(e),
    ensures
        xexp_list(evs, m + 1, el).contains(e),
{
    let l = xexp_list(evs, m, el);
    let x = e;
    assert((m + 1) - 1 == m);
    if !l.contains(x) {
        assert(xexp_list(evs, m + 1, el) == l.push(x));
        assert(l.push(x)[l.len() as int] == x);
    } else {
        assert(xexp_list(evs, m + 1, el) == l);
    }
}

// =============================================================================================
// The choices
// =============================================================================================

/// The number of elements of `sl` below `n`.
pub open spec fn xrank(sl: Seq<nat>, n: nat) -> nat
    decreases sl.len(),
{
    if sl.len() == 0 {
        0
    } else {
        xrank(sl.drop_last(), n) + (if sl.last() < n { 1nat } else { 0nat })
    }
}

pub proof fn lemma_xrank_le(sl: Seq<nat>, n: nat)
    ensures
        xrank(sl, n) <= sl.len(),
    decreases sl.len(),
{
    if sl.len() > 0 {
        lemma_xrank_le(sl.drop_last(), n);
    }
}

pub proof fn lemma_xrank_mono(sl: Seq<nat>, n: nat, n2: nat)
    requires
        n <= n2,
    ensures
        xrank(sl, n) <= xrank(sl, n2),
    decreases sl.len(),
{
    if sl.len() > 0 {
        lemma_xrank_mono(sl.drop_last(), n, n2);
    }
}

/// An element of `sl` below `n2` and not below `n` counts for `n2`.
pub proof fn lemma_xrank_lt(sl: Seq<nat>, x: nat, n: nat, n2: nat)
    requires
        sl.contains(x),
        n <= x < n2,
    ensures
        xrank(sl, n) < xrank(sl, n2),
    decreases sl.len(),
{
    let sp = sl.drop_last();
    if sl.last() == x {
        lemma_xrank_mono(sp, n, n2);
    } else {
        let i = choose|i: int| 0 <= i < sl.len() && sl[i] == x;
        assert(i < sl.len() - 1);
        assert(sp[i] == x);
        lemma_xrank_lt(sp, x, n, n2);
    }
}

/// The rank grows by one at each element.
pub proof fn lemma_xrank_succ(sl: Seq<nat>, n: nat)
    requires
        sl.no_duplicates(),
    ensures
        xrank(sl, n + 1) == xrank(sl, n) + (if sl.contains(n) { 1nat } else { 0nat }),
    decreases sl.len(),
{
    if sl.len() > 0 {
        let sp = sl.drop_last();
        assert(sp.no_duplicates());
        lemma_xrank_succ(sp, n);
        if sl.last() == n {
            assert(!sp.contains(n)) by {
                if sp.contains(n) {
                    let i = choose|i: int| 0 <= i < sp.len() && sp[i] == n;
                    assert(sl[i] == sl[sl.len() - 1]);
                }
            }
        } else {
            assert(sl.contains(n) == sp.contains(n)) by {
                if sl.contains(n) {
                    let i = choose|i: int| 0 <= i < sl.len() && sl[i] == n;
                    assert(i < sl.len() - 1);
                    assert(sp[i] == n);
                }
                if sp.contains(n) {
                    let i = choose|i: int| 0 <= i < sp.len() && sp[i] == n;
                    assert(sl[i] == n);
                }
            }
        }
    }
}

/// Distinct elements have distinct ranks.
pub proof fn lemma_xrank_inj(sl: Seq<nat>, x: nat, x2: nat)
    requires
        sl.contains(x),
        sl.contains(x2),
        xrank(sl, x) == xrank(sl, x2),
    ensures
        x == x2,
{
    if x < x2 {
        lemma_xrank_lt(sl, x, x, x2);
    } else if x2 < x {
        lemma_xrank_lt(sl, x2, x2, x);
    }
}

/// An element's rank is below the length.
pub proof fn lemma_xrank_elem(sl: Seq<nat>, x: nat)
    requires
        sl.contains(x),
    ensures
        xrank(sl, x) < sl.len(),
    decreases sl.len(),
{
    let sp = sl.drop_last();
    lemma_xrank_le(sp, x);
    if sl.last() != x {
        let i = choose|i: int| 0 <= i < sl.len() && sl[i] == x;
        assert(i < sl.len() - 1);
        assert(sp[i] == x);
        lemma_xrank_elem(sp, x);
    }
}

/// Every element below `n` counts: the rank of a bound above all elements is the length.
pub proof fn lemma_xrank_all(sl: Seq<nat>, n: nat)
    requires
        forall|i: int| 0 <= i < sl.len() ==> #[trigger] sl[i] < n,
    ensures
        xrank(sl, n) == sl.len(),
    decreases sl.len(),
{
    if sl.len() > 0 {
        let sp = sl.drop_last();
        assert forall|i: int| 0 <= i < sp.len() implies #[trigger] sp[i] < n by {
            assert(sp[i] == sl[i]);
        }
        lemma_xrank_all(sp, n);
    }
}

/// The instance: `W` at `y`, `T` at `tt`, exposure slot `E1 + r` at the element of `sl` of rank `r`.
pub open spec fn xch(y: Option<nat>, tt: Option<nat>, sl: Seq<nat>) -> spec_fn(nat) -> u8 {
    |n: nat| if y == Some(n) {
        0u8
    } else if tt == Some(n) {
        1u8
    } else if sl.contains(n) {
        (2 + xrank(sl, n)) as u8
    } else {
        6u8
    }
}

pub proof fn lemma_xch_targets(y: Option<nat>, tt: Option<nat>, sl: Seq<nat>)
    requires
        y is Some && tt is Some ==> y != tt,
        sl.len() <= 4,
    ensures
        xtargets(xch(y, tt, sl), y, tt),
{
    let ch = xch(y, tt, sl);
    assert forall|n: nat| #[trigger] ch(n) == 0u8 implies y == Some(n) by {
        if y != Some(n) && tt != Some(n) && sl.contains(n) {
            lemma_xrank_elem(sl, n);
        }
    }
    assert forall|n: nat| #[trigger] ch(n) == 1u8 implies tt == Some(n) by {
        if y != Some(n) && tt != Some(n) && sl.contains(n) {
            lemma_xrank_elem(sl, n);
        }
    }
}

// =============================================================================================
// The exposure slots hold the first exposed tags
// =============================================================================================

/// The exposure slots hold the elements of `sl` created so far, in creation order.
pub open spec fn xe_inv(a: AbsState, d: XDrv, sl: Seq<nat>) -> bool {
    &&& forall|r: int| 0 <= r < 4 ==> #[trigger] kslot(d.s, 2 + r).chosen == (r < xrank(sl,
        a.count))
    &&& forall|r: int|
        0 <= r < 4 && #[trigger] kslot(d.s, 2 + r).chosen ==> sl.contains(d.hold[2 + r]) && xrank(
            sl, d.hold[2 + r]) == r
}

/// A retag's facts for an exposure slot `j`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xe_nb_facts(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, p: TPtr, g: Retag,
    j: int)
    requires
        xrel(a, d),
        root_ok(tree_new_tag(a, p, g)),
        2 <= j < 6,
    ensures
        ({
            let n = d.tags.len() as nat;
            let c = ch(n);
            let pl = xpl(d, p, g, c);
            let d2 = xnew(c, d, p, g, xs2(d, p, g, c));
            let k = d.s.expose_slots;
            &&& kslot(d2.s, j).chosen == (kslot(d.s, j).chosen || kpick(pl, j))
            &&& d2.hold[j] == (if kpick(pl, j) { n } else { d.hold[j] })
            &&& kpick(pl, j) == (pl.fresh && c == j as u8 && !kslot(d.s, j).chosen && k >= j - 1
                && (j >= 3 ==> kslot(d.s, j - 1).chosen))
            &&& d2.s.expose_slots == k
        }),
{
    hide(knb_state);
    hide(knb_tag);
    let n = d.tags.len() as nat;
    let c = ch(n);
    let pl = xpl(d, p, g, c);
    let s2 = xs2(d, p, g, c);
    lemma_xstr_get(a, d);
    lemma_xnew_parts(c, d, p, g, s2);
    lemma_xnb_state(d, p, g, c, j);
    reveal(fill_fn);
}

/// Every event keeps the exposure slots' invariant, if each element of `sl` the code creates is a
/// tag it knows.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xe_step(a: AbsState, d: XDrv, ev: TEv, code: u8, d2: XDrv, y: Option<nat>,
    tt: Option<nat>, sl: Seq<nat>)
    requires
        xrel(a, d),
        xstep(xch(y, tt, sl), d, ev, code, d2),
        tree_step(a, ev) is Ok,
        xe_inv(a, d, sl),
        sl.no_duplicates(),
        sl.len() <= d.s.expose_slots,
        forall|i: int| 0 <= i < sl.len() ==> Some(#[trigger] sl[i]) != y && Some(sl[i]) != tt,
        sl.contains(a.count) && tree_step(a, ev)->Ok_0.count == a.count + 1 ==> d2.tags[a.count as int]
            != WATCHED_UNKNOWN_TAG,
    ensures
        xe_inv(tree_step(a, ev)->Ok_0, d2, sl),
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(kexpose);
    hide(knb_state);
    hide(tree_access);
    let ch = xch(y, tt, sl);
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
                assert forall|r: int| 0 <= r < 4 implies #[trigger] kslot(d1.s, 2 + r).chosen
                    == kslot(d.s, 2 + r).chosen by {
                    lemma_kshape_j(d.s, s1, 2 + r);
                }
            } else {
                assert(d1 == d);
            }
            assert(n == a.count);
            lemma_root_step(a, ev);
            assert(b == tree_new_tag(a1, p, g));
            let c = ch(n);
            let pl = xpl(d1, p, g, c);
            assert(d2 == xnew(c, d1, p, g, xs2(d1, p, g, c)));
            lemma_xhold_nb_facts(ch, a1, d1, p, g, 0);
            assert(d1.s.expose_slots == d.s.expose_slots) by {
                if rd {
                    lemma_kaccess_kshape(d.s, tag, false, true);
                }
            }
            assert(sl.no_duplicates());
            lemma_xrank_succ(sl, n);
            let rk = xrank(sl, n);
            assert forall|r: int| 0 <= r < 4 implies #[trigger] kslot(d2.s, 2 + r).chosen == (r
                < xrank(sl, b.count)) && (kslot(d2.s, 2 + r).chosen ==> sl.contains(d2.hold[2 + r])
                && xrank(sl, d2.hold[2 + r]) == r) by {
                lemma_xe_nb_facts(ch, a1, d1, p, g, 2 + r);
                if r >= 1 {
                    lemma_xe_nb_facts(ch, a1, d1, p, g, 1 + r);
                }
                if kpick(pl, 2 + r) {
                    assert(c == (2 + r) as u8);
                    assert(sl.contains(n)) by {
                        if !sl.contains(n) {
                            assert(c == 0u8 || c == 1u8 || c == 6u8);
                        }
                    }
                    lemma_xrank_elem(sl, n);
                    assert(c == (2 + rk) as u8);
                    assert(r == rk);
                }
                if sl.contains(n) && b.count == a.count + 1 && r == rk {
                    // `n` fills the exposure slot of its rank.
                    lemma_xrank_elem(sl, n);
                    assert(rk < sl.len());
                    assert(c == (2 + rk) as u8);
                    assert(pl.fresh);
                    if rk >= 1 {
                        let r1 = rk as int - 1;
                        assert(kslot(d.s, 2 + r1).chosen == (r1 < xrank(sl, a.count)));
                        assert(kslot(d1.s, 2 + r1).chosen == kslot(d.s, 2 + r1).chosen);
                        assert(2 + r1 == 1 + rk as int);
                        assert(kslot(d1.s, 1 + rk as int).chosen);
                    }
                    assert(kpick(pl, 2 + r));
                }
            }
        },
        _ => {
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
                    }
                },
                TEv::Expose(p) => {
                    lemma_expose_ti_step(a, p);
                },
                _ => {},
            }
            assert forall|r: int| 0 <= r < 4 implies #[trigger] kslot(d2.s, 2 + r).chosen
                == kslot(d.s, 2 + r).chosen by {
                if ev is Expose {
                    lemma_kexpose_cases_eq(d.s, xtag(d, ev->Expose_0), 2 + r);
                } else {
                    lemma_kshape_j(d.s, d2.s, 2 + r);
                }
            }
            assert(d2.hold == d.hold);
            assert(b.count == a.count);
        },
    }
}

// =============================================================================================
// The run of an instance, built event by event
// =============================================================================================

/// The code's next verdict and state (`xstep` as a function; an exposure must also be feasible).
pub open spec fn xnext(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv) -> (u8, XDrv) {
    match ev {
        TEv::Access(p, wr) => {
            let r = kaccess(d.s, xtag(d, p), wr, true);
            (r.0, XDrv { s: r.1, ..d })
        },
        TEv::Retag(p, g) => {
            let tag = xtag(d, p);
            let rd = if g.covers && !new_is_cell(g) {
                kaccess(d.s, tag, false, true)
            } else {
                (WATCHED_OK, d.s)
            };
            let n = d.tags.len() as nat;
            (rd.0, xnew(ch(n), XDrv { s: rd.1, ..d }, p, g, knb_state(rd.1, tag, true, g.covers,
                g.in_cell, g.freeze, g.is_shared, g.is_protected, g.is_strong, ch(n), true)))
        },
        TEv::EndProt(t) => if t < d.tags.len() {
            let r = kend(d.s, d.tags[t as int]);
            (r.0, XDrv { s: r.1, ..d })
        } else {
            (WATCHED_OK, d)
        },
        TEv::Dealloc(p) => {
            let r = kdealloc(d.s, xtag(d, p), true);
            (r.0, XDrv { s: r.1, ..d })
        },
        TEv::Expose(p) => {
            let r = kexpose(d.s, xtag(d, p), true);
            (WATCHED_OK, XDrv { s: r.1, ..d })
        },
    }
}

pub open spec fn xfeasible(d: XDrv, ev: TEv) -> bool {
    ev is Expose ==> kexpose(d.s, xtag(d, ev->Expose_0), true).0
}

pub proof fn lemma_xnext_step(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv)
    requires
        xfeasible(d, ev),
    ensures
        xstep(ch, d, ev, xnext(ch, d, ev).0, xnext(ch, d, ev).1),
{
}

/// A run extended by one event.
pub proof fn lemma_xtrace_push(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    ev: TEv, code: u8, d2: XDrv)
    requires
        xtrace(ch, evs, tr, codes),
        xstep(ch, tr[evs.len() as int], ev, code, d2),
    ensures
        xtrace(ch, evs.push(ev), tr.push(d2), codes.push(code)),
        tr.push(d2)[0] == tr[0],
{
    let evs2 = evs.push(ev);
    let tr2 = tr.push(d2);
    let codes2 = codes.push(code);
    assert forall|k: int| 0 <= k < evs2.len() implies #[trigger] xstep(ch, tr2[k], evs2[k],
        codes2[k], tr2[k + 1]) by {
        if k < evs.len() {
            assert(xstep(ch, tr[k], evs[k], codes[k], tr[k + 1]));
        }
    }
}

/// A5 holds on the prefixes of a run where it holds.
pub proof fn lemma_a5_prefix(evs: Seq<TEv>, m: nat)
    requires
        a5_frames(evs),
        m <= evs.len(),
    ensures
        a5_frames(evs.take(m as int)),
{
    let e = evs.take(m as int);
    assert forall|i: int, x: nat, mm: int|
        #![trigger prot_at(e, i, x), e[mm]]
        0 <= i < mm < e.len() && e[i] is EndProt && !(e[mm] is EndProt) && e[i]->EndProt_0 < x
            && prot_at(e, i, x) implies exists|jj: int| i < jj < mm && #[trigger] e[jj]
            == TEv::EndProt(x) by {
        assert(e.take(i) =~= evs.take(i));
        assert(prot_at(evs, i, x));
        assert(evs[mm] == e[mm]);
        let jj = choose|jj: int| i < jj < mm && #[trigger] evs[jj] == TEv::EndProt(x);
        assert(e[jj] == evs[jj]);
    }
}

/// A filled slot stays filled with the same tag.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xchosen_step(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, ev: TEv, code: u8,
    d2: XDrv, j: int)
    requires
        xrel(a, d),
        xstep(ch, d, ev, code, d2),
        tree_step(a, ev) is Ok,
        0 <= j < 6,
        kslot(d.s, j).chosen,
    ensures
        kslot(d2.s, j).chosen,
        d2.hold[j] == d.hold[j],
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(kexpose);
    hide(knb_state);
    hide(tree_access);
    lemma_xstr_get(a, d);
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
                lemma_kshape_j(d.s, s1, j);
            } else {
                assert(d1 == d);
            }
            lemma_root_step(a, ev);
            assert(d2 == xnew(ch(n), d1, p, g, xs2(d1, p, g, ch(n))));
            if j < 2 {
                lemma_xhold_nb_facts(ch, a1, d1, p, g, j);
            } else {
                lemma_xe_nb_facts(ch, a1, d1, p, g, j);
            }
        },
        TEv::Access(p, wr) => {
            lemma_kaccess_kshape(d.s, xtag(d, p), wr, true);
            lemma_kshape_j(d.s, d2.s, j);
        },
        TEv::Dealloc(p) => {
            lemma_kdealloc_kshape(d.s, xtag(d, p), true);
            lemma_kshape_j(d.s, d2.s, j);
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_kend_kshape(d.s, d.tags[t as int]);
                lemma_kshape_j(d.s, d2.s, j);
            }
        },
        TEv::Expose(p) => {
            lemma_kexpose_cases_eq(d.s, xtag(d, p), j);
        },
    }
}

/// Along an accepted run, a filled slot stays filled with the same tag.
pub proof fn lemma_xchosen_persist(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m1: nat, m2: nat, j: int)
    requires
        xtrace(ch, evs, tr, codes),
        m1 <= m2 <= evs.len(),
        tree_ok(evs.take(m2 as int)),
        0 <= j < 6,
        kslot(tr[m1 as int].s, j).chosen,
    ensures
        kslot(tr[m2 as int].s, j).chosen,
        tr[m2 as int].hold[j] == tr[m1 as int].hold[j],
    decreases m2 - m1,
{
    if m2 > m1 {
        let cur = evs.take(m2 as int);
        let pre = evs.take(m2 - 1);
        assert(cur.drop_last() =~= pre);
        assert(cur.last() == evs[m2 - 1]);
        lemma_tree_prefix(cur);
        lemma_xchosen_persist(ch, evs, tr, codes, m1, (m2 - 1) as nat, j);
        theorem_kstruct(ch, evs, tr, codes, (m2 - 1) as nat);
        let k = (m2 - 1) as int;
        assert(xstep(ch, tr[k], evs[k], codes[k], tr[k + 1]));
        assert(k + 1 == m2 as int);
        lemma_xchosen_step(ch, tree_run(pre)->Ok_0, tr[k], evs[k], codes[k], tr[m2 as int], j);
    }
}

/// The bookkeeping only appends.
pub proof fn lemma_xsh_prefix(ev0: bool, evs: Seq<TEv>, m: nat, m2: nat)
    requires
        m <= m2 <= evs.len(),
    ensures
        xsh_run(ev0, evs.take(m as int)).ukn.len() <= xsh_run(ev0, evs.take(m2 as int)).ukn.len(),
        forall|i: int|
            0 <= i < xsh_run(ev0, evs.take(m as int)).ukn.len() ==> #[trigger] xsh_run(ev0,
                evs.take(m as int)).ukn[i] == xsh_run(ev0, evs.take(m2 as int)).ukn[i],
    decreases m2 - m,
{
    if m2 > m {
        lemma_xsh_prefix(ev0, evs, m, (m2 - 1) as nat);
        let cur = evs.take(m2 as int);
        let pre = evs.take(m2 - 1);
        assert(cur.drop_last() =~= pre);
        assert(cur.last() == evs[m2 - 1]);
        let sh = xsh_run(ev0, pre);
        let sh2 = xsh_run(ev0, cur);
        assert(sh2 == xsh_step(sh, ev0, evs[m2 - 1]));
        assert(sh2.ukn.len() >= sh.ukn.len());
        assert forall|i: int| 0 <= i < sh.ukn.len() implies #[trigger] sh2.ukn[i] == sh.ukn[i] by {}
    }
}

/// A tag's `cell` flag is fixed along an accepted run.
pub proof fn lemma_cell_run(evs: Seq<TEv>, m1: nat, m2: nat, x: nat)
    requires
        m1 <= m2 <= evs.len(),
        tree_ok(evs.take(m2 as int)),
        x < tree_run(evs.take(m1 as int))->Ok_0.count,
    ensures
        x < tree_run(evs.take(m2 as int))->Ok_0.count,
        tree_run(evs.take(m2 as int))->Ok_0.nodes[x].cell == tree_run(evs.take(
            m1 as int))->Ok_0.nodes[x].cell,
    decreases m2 - m1,
{
    if m2 > m1 {
        let cur = evs.take(m2 as int);
        let pre = evs.take(m2 - 1);
        assert(cur.drop_last() =~= pre);
        assert(cur.last() == evs[m2 - 1]);
        lemma_tree_prefix(cur);
        lemma_cell_run(evs, m1, (m2 - 1) as nat, x);
        lemma_ti_run(pre);
        lemma_count_step(tree_run(pre)->Ok_0, evs[m2 - 1]);
        lemma_step_shape_cell(tree_run(pre)->Ok_0, evs[m2 - 1], x);
    }
}

// =============================================================================================
// The instance's exposure slots
// =============================================================================================

/// The tags an exposure slot may hold: created and known before the failing event `kk` (a
/// `Cell` too), not the root, nor `W`'s or `T`'s target.
pub open spec fn xel(evs: Seq<TEv>, kk: nat, ev0: bool, y: Option<nat>, tt: Option<nat>) -> spec_fn(
    nat,
) -> bool {
    |x: nat|
        x != 0 && Some(x) != y && Some(x) != tt && x < tree_run(evs.take(kk as int))->Ok_0.count
            && !xsh_run(ev0, evs.take(kk as int)).ukn[x as int]
}

/// The first `k` of them by first exposure.
pub open spec fn xsl(evs: Seq<TEv>, kk: nat, ev0: bool, y: Option<nat>, tt: Option<nat>, k: u8)
    -> Seq<nat> {
    let l = xexp_list(evs, kk, xel(evs, kk, ev0, y, tt));
    l.take(if l.len() <= k as nat { l.len() as int } else { k as int })
}

pub proof fn lemma_xsl_props(evs: Seq<TEv>, kk: nat, ev0: bool, y: Option<nat>, tt: Option<nat>,
    k: u8)
    requires
        kk <= evs.len(),
        tree_ok(evs.take(kk as int)),
    ensures
        ({
            let el = xel(evs, kk, ev0, y, tt);
            let l = xexp_list(evs, kk, el);
            let sl = xsl(evs, kk, ev0, y, tt, k);
            &&& sl.len() <= k
            &&& sl.len() <= l.len()
            &&& sl == l.take(sl.len() as int)
            &&& sl.len() < k ==> sl == l
            &&& sl.no_duplicates()
            &&& forall|i: int| 0 <= i < sl.len() ==> el(#[trigger] sl[i])
        }),
{
    let el = xel(evs, kk, ev0, y, tt);
    let l = xexp_list(evs, kk, el);
    let sl = xsl(evs, kk, ev0, y, tt, k);
    lemma_xexp_list_props(evs, kk, el);
    assert forall|i: int| 0 <= i < sl.len() implies el(#[trigger] sl[i]) by {
        assert(sl[i] == l[i]);
    }
    assert(sl.no_duplicates()) by {
        assert forall|i: int, i2: int| 0 <= i < sl.len() && 0 <= i2 < sl.len() && i != i2
            implies sl[i] != sl[i2] by {
            assert(sl[i] == l[i] && sl[i2] == l[i2]);
        }
    }
    if sl.len() < k {
        assert(sl =~= l);
    }
}

/// The number of exposure slots is fixed along the run.
pub proof fn lemma_xexpose_slots_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat)
    requires
        xtrace(ch, evs, tr, codes),
        m <= evs.len(),
        tree_ok(evs.take(m as int)),
    ensures
        tr[m as int].s.expose_slots == tr[0].s.expose_slots,
    decreases m,
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(kexpose);
    hide(knb_state);
    if m > 0 {
        let cur = evs.take(m as int);
        let pre = evs.take(m - 1);
        assert(cur.drop_last() =~= pre);
        lemma_tree_prefix(cur);
        lemma_xexpose_slots_run(ch, evs, tr, codes, (m - 1) as nat);
        theorem_kstruct(ch, evs, tr, codes, (m - 1) as nat);
        let k = (m - 1) as int;
        assert(xstep(ch, tr[k], evs[k], codes[k], tr[k + 1]));
        assert(k + 1 == m as int);
        let d = tr[k];
        let a = tree_run(pre)->Ok_0;
        lemma_xstr_get(a, d);
        match evs[k] {
            TEv::Retag(p, g) => {
                let tag = xtag(d, p);
                let rd = g.covers && !new_is_cell(g);
                let n = d.tags.len() as nat;
                let s1 = if rd {
                    kaccess(d.s, tag, false, true).1
                } else {
                    d.s
                };
                if rd {
                    lemma_kaccess_kshape(d.s, tag, false, true);
                }
                let d1 = XDrv { s: s1, ..d };
                lemma_xnb_state(d1, p, g, ch(n), 0);
                lemma_xnew_parts(ch(n), d1, p, g, xs2(d1, p, g, ch(n)));
            },
            TEv::Access(p, wr) => lemma_kaccess_kshape(d.s, xtag(d, p), wr, true),
            TEv::Dealloc(p) => lemma_kdealloc_kshape(d.s, xtag(d, p), true),
            TEv::EndProt(t) => {
                if t < d.tags.len() {
                    lemma_kend_kshape(d.s, d.tags[t as int]);
                }
            },
            TEv::Expose(p) => {
                assert(kexpose(d.s, xtag(d, p), true).1.expose_slots == d.s.expose_slots) by {
                    reveal(kexpose);
                }
            },
        }
    }
}

/// A new element of the exposure slots' set is a tag the code knows.
#[verifier::spinoff_prover]
pub proof fn lemma_xnew_known(evs: Seq<TEv>, kk: nat, tr: Seq<XDrv>, codes: Seq<u8>, m: nat,
    y: Option<nat>, tt: Option<nat>)
    requires
        ({
            let ev0 = tr[0].s.exposed_values;
            let sl = xsl(evs, kk, ev0, y, tt, tr[0].s.expose_slots);
            &&& xtrace(xch(y, tt, sl), evs.take(m as int), tr, codes)
            &&& sl.contains(tree_run(evs.take(m - 1))->Ok_0.count)
        }),
        1 <= m <= kk <= evs.len(),
        tree_ok(evs.take(kk as int)),
        tree_run(evs.take(m as int))->Ok_0.count == tree_run(evs.take(m - 1))->Ok_0.count + 1,
    ensures
        ({
            let n = tree_run(evs.take(m - 1))->Ok_0.count;
            &&& tr[m as int].tags[n as int] != WATCHED_UNKNOWN_TAG
        }),
{
    let ev0 = tr[0].s.exposed_values;
    let k = tr[0].s.expose_slots;
    let sl = xsl(evs, kk, ev0, y, tt, k);
    let ch = xch(y, tt, sl);
    let e = evs.take(m as int);
    let n = tree_run(evs.take(m - 1))->Ok_0.count;
    lemma_tree_take_ok(evs, m as int, kk as int);
    lemma_xsl_props(evs, kk, ev0, y, tt, k);
    let i = choose|i: int| 0 <= i < sl.len() && sl[i] == n;
    assert(xel(evs, kk, ev0, y, tt)(sl[i]));
    assert(e.take(m as int) =~= evs.take(m as int));
    theorem_xsh(ch, e, tr, codes, m);
    theorem_kstruct(ch, e, tr, codes, m);
    lemma_xstr_get(tree_run(evs.take(m as int))->Ok_0, tr[m as int]);
    lemma_xsh_prefix(ev0, evs, m, kk);
    lemma_cell_run(evs, m, kk, n);
}

/// The exposure slots' invariant along the instance's run.
pub proof fn lemma_xrun_xe(evs: Seq<TEv>, kk: nat, tr: Seq<XDrv>, codes: Seq<u8>, m: nat,
    y: Option<nat>, tt: Option<nat>)
    requires
        ({
            let ev0 = tr[0].s.exposed_values;
            let sl = xsl(evs, kk, ev0, y, tt, tr[0].s.expose_slots);
            xtrace(xch(y, tt, sl), evs.take(m as int), tr, codes)
        }),
        m <= kk <= evs.len(),
        tree_ok(evs.take(kk as int)),
    ensures
        xe_inv(tree_run(evs.take(m as int))->Ok_0, tr[m as int], xsl(evs, kk,
            tr[0].s.exposed_values, y, tt, tr[0].s.expose_slots)),
    decreases m,
{
    let ev0 = tr[0].s.exposed_values;
    let k = tr[0].s.expose_slots;
    let sl = xsl(evs, kk, ev0, y, tt, k);
    let ch = xch(y, tt, sl);
    let e = evs.take(m as int);
    lemma_xsl_props(evs, kk, ev0, y, tt, k);
    lemma_tree_take_ok(evs, m as int, kk as int);
    if m == 0 {
        assert(evs.take(0) =~= Seq::<TEv>::empty());
        assert forall|i: int| 0 <= i < sl.len() implies #[trigger] sl[i] >= 1 by {}
        assert(xrank(sl, 1) == 0) by {
            lemma_xrank_zero(sl);
        }
    } else {
        let em = evs.take(m - 1);
        assert(e.take(m - 1) =~= em);
        assert forall|i: int| 0 <= i <= m implies #[trigger] e.take(i) =~= evs.take(i) by {}
        lemma_xtrace_take(ch, e, tr, codes, (m - 1) as nat);
        lemma_xrun_xe(evs, kk, tr.take(m as int), codes.take(m - 1), (m - 1) as nat, y, tt);
        let j = (m - 1) as int;
        assert(tr.take(m as int)[j] == tr[j]);
        assert(tr.take(m as int)[0] == tr[0]);
        let cur = evs.take(m as int);
        lemma_tree_prefix(cur);
        assert(cur.drop_last() =~= em);
        theorem_kstruct(ch, e, tr, codes, (m - 1) as nat);
        assert(xstep(ch, tr[j], e[j], codes[j], tr[j + 1]));
        assert(e[j] == evs[j]);
        let a = tree_run(em)->Ok_0;
        let b = tree_run(cur)->Ok_0;
        lemma_xexpose_slots_run(ch, e, tr, codes, (m - 1) as nat);
        if sl.contains(a.count) && b.count == a.count + 1 {
            lemma_xnew_known(evs, kk, tr, codes, m, y, tt);
        }
        lemma_xe_step(a, tr[j], evs[j], codes[j], tr[m as int], y, tt, sl);
    }
}

pub proof fn lemma_xrank_zero(sl: Seq<nat>)
    requires
        forall|i: int| 0 <= i < sl.len() ==> #[trigger] sl[i] >= 1,
    ensures
        xrank(sl, 1) == 0,
    decreases sl.len(),
{
    if sl.len() > 0 {
        let sp = sl.drop_last();
        assert forall|i: int| 0 <= i < sp.len() implies #[trigger] sp[i] >= 1 by {
            assert(sp[i] == sl[i]);
        }
        lemma_xrank_zero(sp);
    }
}

/// A run's prefix is a run.
pub proof fn lemma_xtrace_take(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat)
    requires
        xtrace(ch, evs, tr, codes),
        m <= evs.len(),
    ensures
        xtrace(ch, evs.take(m as int), tr.take(m as int + 1), codes.take(m as int)),
{
    let e = evs.take(m as int);
    let t = tr.take(m as int + 1);
    let c = codes.take(m as int);
    assert forall|k: int| 0 <= k < e.len() implies #[trigger] xstep(ch, t[k], e[k], c[k], t[k + 1]) by {
        assert(xstep(ch, tr[k], evs[k], codes[k], tr[k + 1]));
    }
}

// =============================================================================================
// The instance's run exists: its exposures are feasible
// =============================================================================================

/// The instance's run so far: the choices `xch` with the exposure slots `xsl`, every verdict
/// before event `m` OK.
pub open spec fn xictx(evs: Seq<TEv>, kk: nat, tr: Seq<XDrv>, codes: Seq<u8>, m: nat,
    y: Option<nat>, tt: Option<nat>) -> bool {
    let ev0 = tr[0].s.exposed_values;
    let k = tr[0].s.expose_slots;
    let sl = xsl(evs, kk, ev0, y, tt, k);
    &&& xtrace(xch(y, tt, sl), evs.take(m as int), tr, codes)
    &&& xinit(tr[0])
    &&& m <= kk <= evs.len()
    &&& tree_ok(evs.take(kk as int))
    &&& forall|i: int| 0 <= i < m ==> #[trigger] codes[i] == WATCHED_OK
    &&& y is Some ==> y->Some_0 != 0
    &&& tt is Some ==> tt->Some_0 != 0
    &&& y is Some && tt is Some ==> y != tt
}

/// `tt` is protected at event `tp` of the run (so `T` holds it from its creation on).
pub open spec fn xtt_prot(evs: Seq<TEv>, kk: nat, tt: Option<nat>, tp: nat) -> bool {
    tt is Some ==> tp <= kk && tt->Some_0 < tree_run(evs.take(tp as int))->Ok_0.count && tree_run(
        evs.take(tp as int))->Ok_0.nodes[tt->Some_0].protected
}

/// A slot holds `W`'s and `T`'s targets once created (and known).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_xinst_holds(evs: Seq<TEv>, kk: nat, tr: Seq<XDrv>, codes: Seq<u8>, m: nat,
    y: Option<nat>, tt: Option<nat>, tp: nat, x: nat)
    requires
        xictx(evs, kk, tr, codes, m, y, tt),
        xtt_prot(evs, kk, tt, tp),
        x < tree_run(evs.take(m as int))->Ok_0.count,
        !tree_run(evs.take(m as int))->Ok_0.nodes[x].cell,
        tr[m as int].tags[x as int] != WATCHED_UNKNOWN_TAG,
        y == Some(x) || tt == Some(x),
    ensures
        xany(tr[m as int], x),
{
    let ev0 = tr[0].s.exposed_values;
    let k = tr[0].s.expose_slots;
    let sl = xsl(evs, kk, ev0, y, tt, k);
    let ch = xch(y, tt, sl);
    let e = evs.take(m as int);
    lemma_xsl_props(evs, kk, ev0, y, tt, k);
    lemma_xch_targets(y, tt, sl);
    lemma_tree_take_ok(evs, m as int, kk as int);
    assert forall|i: int| 0 <= i <= m implies #[trigger] e.take(i) =~= evs.take(i) by {}
    lemma_xrun_holds(ch, e, tr, codes, m, y, tt);
    let a = tree_run(evs.take(m as int))->Ok_0;
    let d = tr[m as int];
    if tt is Some {
        lemma_tree_take_ok(evs, tp as int, kk as int);
    }
    if y == Some(x) {
        assert(xheld(d, 0, x));
    } else if tp >= m {
        // Protected at `tp`, so at `m` too.
        if !a.nodes[x].protected {
            lemma_stays_unprotected(evs, m as int, tp as int, x);
        }
        assert(xheld(d, 1, x));
    } else {
        // `T` took it before `tp` and keeps it.
        theorem_xsh(ch, e, tr, codes, tp);
        theorem_xsh(ch, e, tr, codes, m);
        theorem_kstruct(ch, e, tr, codes, tp);
        let atp = tree_run(evs.take(tp as int))->Ok_0;
        lemma_xstr_get(atp, tr[tp as int]);
        lemma_xsh_prefix(ev0, evs, tp, m);
        lemma_cell_run(evs, tp, m, x);
        lemma_xrun_holds(ch, e, tr, codes, tp, y, tt);
        assert(kslot(tr[tp as int].s, 1).chosen);
        lemma_xchosen_persist(ch, e, tr, codes, tp, m, 1);
        assert(xheld(d, 1, x));
    }
}

/// An exposure of a tag no slot holds, while the trees are known: the tag is one the exposure
/// slots may hold, not one they hold.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xfeas_x(evs: Seq<TEv>, kk: nat, tr: Seq<XDrv>, codes: Seq<u8>, m: nat,
    y: Option<nat>, tt: Option<nat>, tp: nat, e0: nat)
    requires
        xictx(evs, kk, tr, codes, m, y, tt),
        xtt_prot(evs, kk, tt, tp),
        xtgt_ok(evs, kk, y, tt),
        m < kk,
        e0 < tree_run(evs.take(m as int))->Ok_0.count,
        tr[m as int].tags[e0 as int] != 0u8,
        tr[m as int].tags[e0 as int] <= 0xCDu8,
        !xany(tr[m as int], e0),
    ensures
        ({
            let ev0 = tr[0].s.exposed_values;
            &&& xel(evs, kk, ev0, y, tt)(e0)
            &&& !xsl(evs, kk, ev0, y, tt, tr[0].s.expose_slots).contains(e0)
        }),
{
    let ev0 = tr[0].s.exposed_values;
    let k = tr[0].s.expose_slots;
    let sl = xsl(evs, kk, ev0, y, tt, k);
    let ch = xch(y, tt, sl);
    let e = evs.take(m as int);
    let a = tree_run(evs.take(m as int))->Ok_0;
    let d = tr[m as int];
    lemma_xsl_props(evs, kk, ev0, y, tt, k);
    lemma_xch_targets(y, tt, sl);
    lemma_tree_take_ok(evs, m as int, kk as int);
    assert forall|i: int| 0 <= i <= m implies #[trigger] e.take(i) =~= evs.take(i) by {}
    theorem_kstruct(ch, e, tr, codes, m);
    lemma_xstr_get(a, d);
    lemma_xrun_holds(ch, e, tr, codes, m, y, tt);
    lemma_xrun_xe(evs, kk, tr, codes, m, y, tt);
    theorem_xsh(ch, e, tr, codes, m);
    let x = e0;
    assert(xtag_ok(a, d, e0));
    assert(x != 0);
    lemma_cell_run(evs, m, kk, x);
    if y == Some(x) || tt == Some(x) {
        // `W`'s and `T`'s targets are not `Cell`s: `W` or `T` holds `x`.
        assert(!a.nodes[x].cell);
        lemma_xinst_holds(evs, kk, tr, codes, m, y, tt, tp, x);
    }
    lemma_count_grows(evs, m as int, kk as int);
    lemma_xsh_prefix(ev0, evs, m, kk);
    assert(xel(evs, kk, ev0, y, tt)(x));
    // An element of `sl` created by now is held by its exposure slot.
    if sl.contains(x) {
        lemma_xrank_lt(sl, x, x, a.count);
        lemma_xrank_elem(sl, x);
        let r = xrank(sl, x) as int;
        assert(kslot(d.s, 2 + r).chosen);
        lemma_xrank_inj(sl, d.hold[2 + r], x);
        assert(xheld(d, 2 + r, x));
    }
}

/// Every exposure slot is filled and exposed when a tag no slot holds is exposed.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xfeas_full(evs: Seq<TEv>, kk: nat, tr: Seq<XDrv>, codes: Seq<u8>, m: nat,
    y: Option<nat>, tt: Option<nat>, x: nat)
    requires
        xictx(evs, kk, tr, codes, m, y, tt),
        m < kk,
        xexp_list(evs, m + 1, xel(evs, kk, tr[0].s.exposed_values, y, tt)).contains(x),
        !xsl(evs, kk, tr[0].s.exposed_values, y, tt, tr[0].s.expose_slots).contains(x),
    ensures
        ({
            let k = tr[0].s.expose_slots;
            let s = tr[m as int].s;
            forall|r: int| 0 <= r < k ==> #[trigger] kslot(s, 2 + r).chosen && kslot(s, 2
                + r).exposed
        }),
{
    let ev0 = tr[0].s.exposed_values;
    let k = tr[0].s.expose_slots;
    let el = xel(evs, kk, ev0, y, tt);
    let sl = xsl(evs, kk, ev0, y, tt, k);
    let ch = xch(y, tt, sl);
    let e = evs.take(m as int);
    let a = tree_run(evs.take(m as int))->Ok_0;
    let d = tr[m as int];
    let l = xexp_list(evs, kk, el);
    let lm = xexp_list(evs, m, el);
    let lm1 = xexp_list(evs, m + 1, el);
    lemma_xsl_props(evs, kk, ev0, y, tt, k);
    lemma_tree_take_ok(evs, m as int, kk as int);
    assert forall|i: int| 0 <= i <= m implies #[trigger] e.take(i) =~= evs.take(i) by {}
    theorem_kstruct(ch, e, tr, codes, m);
    lemma_xstr_get(a, d);
    lemma_xexr_get(a, d);
    lemma_xrun_xe(evs, kk, tr, codes, m, y, tt);
    lemma_xexp_list_prefix(evs, m + 1, kk, el);
    lemma_xexp_list_prefix(evs, m, m + 1, el);
    lemma_xexp_list_props(evs, m, el);
    // `x` comes after the first `k` in the list, so they were all exposed before event `m`.
    let idx = choose|i: int| 0 <= i < lm1.len() && lm1[i] == x;
    assert(l[idx] == x);
    assert(sl.len() == k) by {
        if sl.len() < k {
            assert(sl == l);
            assert(sl.contains(x));
        }
    }
    assert(idx >= k as int) by {
        if idx < k as int {
            assert(sl[idx] == l[idx]);
        }
    }
    assert(lm.len() >= k) by {
        if lm.len() < k {
            if lm.contains(x) {
                let i2 = choose|i2: int| 0 <= i2 < lm.len() && lm[i2] == x;
                assert(lm1[i2] == x);
            } else {
                assert(lm1 == lm || lm1.len() == lm.len() + 1);
            }
        }
    }
    assert forall|i: int| 0 <= i < sl.len() implies #[trigger] sl[i] == lm[i] by {
        assert(sl[i] == l[i]);
        assert(l[i] == lm1[i]);
        assert(lm1[i] == lm[i]);
    }
    assert forall|i: int| 0 <= i < sl.len() implies #[trigger] sl[i] < a.count by {
        assert(sl[i] == lm[i]);
    }
    lemma_xrank_all(sl, a.count);
    assert forall|r: int| 0 <= r < k implies #[trigger] kslot(d.s, 2 + r).chosen && kslot(d.s, 2
        + r).exposed by {
        assert(kslot(d.s, 2 + r).chosen);
        let h = d.hold[2 + r];
        assert(sl.contains(h));
        let i = choose|i: int| 0 <= i < sl.len() && sl[i] == h;
        assert(sl[i] == lm[i]);
        assert(a.nodes[h].exposed);
        assert(xslot_exp(a, d, 2 + r));
    }
}

/// The instance's exposures are feasible.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xfeas(evs: Seq<TEv>, kk: nat, tr: Seq<XDrv>, codes: Seq<u8>, m: nat,
    y: Option<nat>, tt: Option<nat>, tp: nat)
    requires
        xictx(evs, kk, tr, codes, m, y, tt),
        xtt_prot(evs, kk, tt, tp),
        xtgt_ok(evs, kk, y, tt),
        m < kk,
    ensures
        xfeasible(tr[m as int], evs[m as int]),
{
    let ev0 = tr[0].s.exposed_values;
    let k = tr[0].s.expose_slots;
    let el = xel(evs, kk, ev0, y, tt);
    let sl = xsl(evs, kk, ev0, y, tt, k);
    let ch = xch(y, tt, sl);
    let e = evs.take(m as int);
    let a = tree_run(evs.take(m as int))->Ok_0;
    let d = tr[m as int];
    if evs[m as int] is Expose {
        let p = evs[m as int]->Expose_0;
        let tag = xtag(d, p);
        lemma_tree_take_ok(evs, m as int, kk as int);
        assert forall|i: int| 0 <= i <= m implies #[trigger] e.take(i) =~= evs.take(i) by {}
        theorem_kstruct(ch, e, tr, codes, m);
        lemma_xstr_get(a, d);
        lemma_xexpose_slots_run(ch, e, tr, codes, m);
        let infeasible_branch = !(tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG) && !(tag
            > 0xCD) && tag != 0 && !(tag >= 0x40u8 && tag < 0x80u8) && !(tag >= 0x80u8 && tag
            < 0xC0u8 && kcell_mark_first(d.s, tag));
        if infeasible_branch {
            match p {
                TPtr::Tag(e0) => {
                    assert(e0 < d.tags.len());
                    assert(xtag_ok(a, d, e0));
                    let x = e0;
                    lemma_xheld_kind(a, d, e0);
                    lemma_xfeas_x(evs, kk, tr, codes, m, y, tt, tp, e0);
                    lemma_xexp_list_has(evs, m, el, e0);
                    lemma_xfeas_full(evs, kk, tr, codes, m, y, tt, x);
                    let s0 = d.s;
                    assert(kslot(s0, 2) == s0.e1 && kslot(s0, 3) == s0.e2 && kslot(s0, 4) == s0.e3
                        && kslot(s0, 5) == s0.e4);
                    assert(k >= 1 ==> kslot(s0, 2 + 0int).chosen && kslot(s0, 2 + 0int).exposed);
                    assert(k >= 2 ==> kslot(s0, 2 + 1int).chosen && kslot(s0, 2 + 1int).exposed);
                    assert(k >= 3 ==> kslot(s0, 2 + 2int).chosen && kslot(s0, 2 + 2int).exposed);
                    assert(k >= 4 ==> kslot(s0, 2 + 3int).chosen && kslot(s0, 2 + 3int).exposed);
                },
                _ => {},
            }
        }
    }
}

/// The instance's run up to event `i`: it stops at its first verdict that is not OK (`fail`), or
/// it reaches `i` with every verdict OK.
pub open spec fn xbuilt(evs: Seq<TEv>, kk: nat, d0: XDrv, y: Option<nat>, tt: Option<nat>, i: nat,
    r: (bool, nat, Seq<XDrv>, Seq<u8>)) -> bool {
    let (fail, m, tr, codes) = r;
    let sl = xsl(evs, kk, d0.s.exposed_values, y, tt, d0.s.expose_slots);
    let ch = xch(y, tt, sl);
    &&& tr.len() > 0 && tr[0] == d0
    &&& fail ==> m < i && xtrace(ch, evs.take(m as int + 1), tr, codes) && codes[m as int] != WATCHED_OK
        && forall|q: int| 0 <= q < m ==> #[trigger] codes[q] == WATCHED_OK
    &&& !fail ==> m == i && xtrace(ch, evs.take(i as int), tr, codes) && forall|q: int|
        0 <= q < i ==> #[trigger] codes[q] == WATCHED_OK
}

/// The instance's run exists up to any event before the failing one.
pub proof fn lemma_xbuild(evs: Seq<TEv>, kk: nat, d0: XDrv, y: Option<nat>, tt: Option<nat>, tp: nat,
    i: nat) -> (r: (bool, nat, Seq<XDrv>, Seq<u8>))
    requires
        xinit(d0),
        i <= kk <= evs.len(),
        tree_ok(evs.take(kk as int)),
        y is Some ==> y->Some_0 != 0,
        tt is Some ==> tt->Some_0 != 0,
        y is Some && tt is Some ==> y != tt,
        xtt_prot(evs, kk, tt, tp),
        xtgt_ok(evs, kk, y, tt),
    ensures
        xbuilt(evs, kk, d0, y, tt, i, r),
    decreases i,
{
    let sl = xsl(evs, kk, d0.s.exposed_values, y, tt, d0.s.expose_slots);
    let ch = xch(y, tt, sl);
    if i == 0 {
        let tr = seq![d0];
        let codes = Seq::<u8>::empty();
        assert(evs.take(0) =~= Seq::<TEv>::empty());
        (false, 0nat, tr, codes)
    } else {
        let r0 = lemma_xbuild(evs, kk, d0, y, tt, tp, (i - 1) as nat);
        let (fail, m, tr, codes) = r0;
        if fail {
            (true, m, tr, codes)
        } else {
            let q = (i - 1) as nat;
            assert(xictx(evs, kk, tr, codes, q, y, tt));
            lemma_xfeas(evs, kk, tr, codes, q, y, tt, tp);
            let d = tr[q as int];
            let ev = evs[q as int];
            let nx = xnext(ch, d, ev);
            lemma_xnext_step(ch, d, ev);
            assert(evs.take(q as int).len() == q);
            lemma_xtrace_push(ch, evs.take(q as int), tr, codes, ev, nx.0, nx.1);
            assert(evs.take(q as int).push(ev) =~= evs.take(i as int));
            let tr2 = tr.push(nx.1);
            let codes2 = codes.push(nx.0);
            if nx.0 != WATCHED_OK {
                assert(forall|qq: int| 0 <= qq < q ==> #[trigger] codes2[qq] == codes[qq]);
                (true, q, tr2, codes2)
            } else {
                assert(forall|qq: int| 0 <= qq < i ==> #[trigger] codes2[qq] == WATCHED_OK) by {
                    assert forall|qq: int| 0 <= qq < i implies #[trigger] codes2[qq] == WATCHED_OK by {
                        if qq < q {
                            assert(codes2[qq] == codes[qq]);
                        }
                    }
                }
                (false, i, tr2, codes2)
            }
        }
    }
}

// =============================================================================================
// The targets
// =============================================================================================

/// The last index below `n` where `p` holds.
pub proof fn lemma_last_index(p: spec_fn(int) -> bool, n: int) -> (r: Option<int>)
    ensures
        r is Some ==> 0 <= r->Some_0 < n && p(r->Some_0) && forall|i: int| r->Some_0 < i < n ==> !
            #[trigger] p(i),
        r is None ==> forall|i: int| 0 <= i < n ==> !#[trigger] p(i),
    decreases n,
{
    if n <= 0 {
        None
    } else if p(n - 1) {
        Some(n - 1)
    } else {
        let r = lemma_last_index(p, n - 1);
        r
    }
}

/// The event that creates tag `x`.
pub proof fn lemma_creation(evs: Seq<TEv>, kk: nat, x: nat) -> (c: nat)
    requires
        kk <= evs.len(),
        tree_ok(evs.take(kk as int)),
        1 <= x < tree_run(evs.take(kk as int))->Ok_0.count,
    ensures
        c < kk,
        tree_run(evs.take(c as int))->Ok_0.count == x,
        tree_run(evs.take(c as int + 1))->Ok_0.count == x + 1,
    decreases kk,
{
    let cur = evs.take(kk as int);
    let pre = evs.take(kk - 1);
    assert(kk > 0) by {
        if kk == 0 {
            assert(evs.take(0) =~= Seq::<TEv>::empty());
        }
    }
    assert(cur.drop_last() =~= pre);
    assert(cur.last() == evs[kk - 1]);
    lemma_tree_prefix(cur);
    lemma_ti_run(pre);
    lemma_count_step(tree_run(pre)->Ok_0, evs[kk - 1]);
    if x < tree_run(pre)->Ok_0.count {
        lemma_creation(evs, (kk - 1) as nat, x)
    } else {
        assert(((kk - 1) as nat) as int + 1 == kk as int);
        (kk - 1) as nat
    }
}

/// The root never fails an access: it is Active and not protected.
pub proof fn lemma_root_step_ok(a: AbsState, l: ISet<nat>, f: ISet<nat>, wr: bool)
    requires
        root_ok(a),
    ensures
        apply_step(a, l, f, 0, wr) is Some,
{
}

/// The protector end at event `m` changes tag `y`: another tag's end whose access reaches `y`.
pub open spec fn xchg(evs: Seq<TEv>, m: int, y: nat) -> bool {
    &&& evs[m] is EndProt
    &&& evs[m]->EndProt_0 != y
    &&& y < tree_run(evs.take(m))->Ok_0.count
    &&& of_node(xend_mid(tree_run(evs.take(m))->Ok_0, evs[m]->EndProt_0).nodes[y]) != of_node(
        tree_run(evs.take(m))->Ok_0.nodes[y])
}

/// `W` exact at the failing event, for the instance whose `T` holds the tag of the last end that
/// changed `y` (or no `T`, if no end did).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xwexact_at(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    kk: nat, y: nat, tt: Option<nat>, tp: nat)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        kk <= evs.len(),
        tree_ok(evs.take(kk as int)),
        forall|m: int| 0 <= m < kk ==> #[trigger] codes[m] == WATCHED_OK,
        xtargets(ch, Some(y), tt),
        y != 0,
        tt is Some ==> tt->Some_0 != 0 && tt != Some(y),
        y < tree_run(evs.take(kk as int))->Ok_0.count,
        !tree_run(evs.take(kk as int))->Ok_0.nodes[y].cell,
        tr[kk as int].tags[y as int] != WATCHED_UNKNOWN_TAG,
        tt is None ==> forall|m: int| 0 <= m < kk ==> !#[trigger] xchg(evs, m, y),
        tt is Some ==> tp < kk && evs[tp as int] == TEv::EndProt(tt->Some_0) && xchg(evs, tp as int, y)
            && forall|m: int| tp < m < kk ==> !#[trigger] xchg(evs, m, y),
    ensures
        xexact(tree_run(evs.take(kk as int))->Ok_0, tr[kk as int], 0),
        xwhold(tr[kk as int], y),
{
    lemma_xrun_holds(ch, evs, tr, codes, kk, Some(y), tt);
    let c = lemma_creation(evs, kk, y);
    lemma_tree_take_ok(evs, c as int + 1, kk as int);
    theorem_kstruct(ch, evs, tr, codes, (c + 1) as nat);
    lemma_xstr_get(tree_run(evs.take(c as int + 1))->Ok_0, tr[c as int + 1]);
    // `y`'s code tag never changes.
    lemma_xtags_run(ch, evs, tr, codes, (c + 1) as nat, kk, y);
    lemma_cell_run(evs, (c + 1) as nat, kk, y);
    lemma_tree_take_ok(evs, c as int + 1, kk as int);
    if tt is None {
        lemma_xstart_create(ch, evs, tr, codes, c, y, tt);
        assert forall|m: int| c + 1 <= m < kk && #[trigger] evs[m] is EndProt && evs[m]->EndProt_0
            != y implies of_node(xend_mid(tree_run(evs.take(m))->Ok_0, evs[m]->EndProt_0).nodes[y])
            == of_node(tree_run(evs.take(m))->Ok_0.nodes[y]) by {
            assert(!xchg(evs, m, y));
            lemma_tree_take_ok(evs, m, kk as int);
            lemma_count_grows(evs, c as int + 1, m);
        }
        lemma_xrun_wexact(ch, evs, tr, codes, kk, (c + 1) as nat, y, tt);
    } else {
        let t = tt->Some_0;
        let at = tree_run(evs.take(tp as int))->Ok_0;
        lemma_tree_take_ok(evs, tp as int, kk as int);
        lemma_tree_take_ok(evs, tp as int + 1, kk as int);
        // The end applies, so `t` is a protected tag of the allocation's tree.
        assert(t < at.count && end_cond(at.nodes[t]) && at.nodes[t].main);
        // `y` exists at `tp`, after its creation.
        assert(c < tp) by {
            if c >= tp {
                lemma_tree_take_ok(evs, c as int, kk as int);
                lemma_count_grows(evs, tp as int, c as int);
            }
        }
        theorem_kstruct(ch, evs, tr, codes, tp);
        lemma_xstr_get(at, tr[tp as int]);
        lemma_xtags_run(ch, evs, tr, codes, tp, kk, y);
        lemma_cell_run(evs, tp, kk, y);
        lemma_xstart_tend(ch, evs, tr, codes, tp, y, t);
        assert forall|m: int| tp + 1 <= m < kk && #[trigger] evs[m] is EndProt && evs[m]->EndProt_0
            != y implies of_node(xend_mid(tree_run(evs.take(m))->Ok_0, evs[m]->EndProt_0).nodes[y])
            == of_node(tree_run(evs.take(m))->Ok_0.nodes[y]) by {
            assert(!xchg(evs, m, y));
            lemma_tree_take_ok(evs, m, kk as int);
            lemma_count_grows(evs, tp as int, m);
        }
        lemma_xrun_wexact(ch, evs, tr, codes, kk, (tp + 1) as nat, y, tt);
    }
}

/// A tag's code tag never changes along a run.
pub proof fn lemma_xtags_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m1: nat, m2: nat, x: nat)
    requires
        xtrace(ch, evs, tr, codes),
        m1 <= m2 <= evs.len(),
        tree_ok(evs.take(m2 as int)),
        x < tr[m1 as int].tags.len(),
    ensures
        x < tr[m2 as int].tags.len(),
        tr[m2 as int].tags[x as int] == tr[m1 as int].tags[x as int],
    decreases m2 - m1,
{
    if m2 > m1 {
        let cur = evs.take(m2 as int);
        lemma_tree_prefix(cur);
        assert(cur.drop_last() =~= evs.take(m2 - 1));
        lemma_xtags_run(ch, evs, tr, codes, m1, (m2 - 1) as nat, x);
        theorem_kstruct(ch, evs, tr, codes, (m2 - 1) as nat);
        let k = (m2 - 1) as int;
        lemma_xstr_get(tree_run(evs.take(k))->Ok_0, tr[k]);
        assert(xstep(ch, tr[k], evs[k], codes[k], tr[k + 1]));
        assert(k + 1 == m2 as int);
        lemma_xstep_tags(ch, tr[k], evs[k], codes[k], tr[m2 as int], x as int);
    }
}

// =============================================================================================
// The failing event, in the instance's run
// =============================================================================================

/// The facts at the failing event `kk` of an instance's run with every earlier verdict OK.
pub proof fn lemma_xk_state(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    kk: nat, y: Option<nat>, tt: Option<nat>) -> (pend: u8)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        kk < evs.len(),
        tree_ok(evs.take(kk as int)),
        forall|m: int| 0 <= m < kk ==> #[trigger] codes[m] == WATCHED_OK,
        xtargets(ch, y, tt),
        y is Some ==> y->Some_0 != 0,
        tt is Some ==> tt->Some_0 != 0,
    ensures
        ({
            let a = tree_run(evs.take(kk as int))->Ok_0;
            let d = tr[kk as int];
            &&& xrel(a, d)
            &&& xprel(a, d, pend)
            &&& !(evs[kk as int] is EndProt) ==> pend == 0u8
            &&& fact1(a) && fact2(a) && fact3(a)
            &&& xhold_inv(a, d, y, tt)
            &&& xukn_inv(a, d)
            &&& xstep(ch, d, evs[kk as int], codes[kk as int], tr[kk as int + 1])
        }),
{
    let pend = theorem_kperm(ch, evs, tr, codes, kk);
    theorem_kstruct(ch, evs, tr, codes, kk);
    theorem_facts(evs.take(kk as int));
    theorem_fact3(evs.take(kk as int));
    lemma_xrun_holds(ch, evs, tr, codes, kk, y, tt);
    if !(evs[kk as int] is EndProt) {
        lemma_xpend_zero(evs, tr, kk as int, pend);
    }
    assert(xstep(ch, tr[kk as int], evs[kk as int], codes[kk as int], tr[kk as int + 1]));
    pend
}

/// An access that fails at a tag the code lost: the code gives up (the tag's descendants are lost
/// too, and it is protected and initialized only after `lost`).
pub proof fn lemma_xk_ukn(a: AbsState, d: XDrv, p: TPtr, wr: bool, l: ISet<nat>, f: ISet<nat>,
    y0: nat)
    requires
        xrel(a, d),
        xukn_inv(a, d),
        y0 < a.count,
        d.tags[y0 as int] == WATCHED_UNKNOWN_TAG,
        apply_step(a, l, f, y0, wr) is None,
        forall|t: nat| #[trigger] l.contains(t) ==> (p is Tag && p->Tag_0 < a.count && a.nodes[
            p->Tag_0].ancestors.contains(t)) || a.nodes[t].main,
        forall|t: nat| #[trigger] l.contains(t) || f.contains(t) ==> !a.nodes[t].cell,
    ensures
        kaccess(d.s, xtag(d, p), wr, true).0 != WATCHED_OK,
{
    lemma_xstr_get(a, d);
    lemma_klost(d.s);
    lemma_apply_step(a, l, f, y0, wr);
    assert(xtag_ok(a, d, y0));
    if !d.s.lost {
        if l.contains(y0) {
            assert(!a.nodes[y0].cell);
            assert(eff(a, y0) == y0);
            assert(!a.nodes[y0].main);
            let q = p->Tag_0;
            assert(d.tags[q as int] == WATCHED_UNKNOWN_TAG);
            lemma_kaccess_unknown(d.s, wr);
        } else {
            assert(f.contains(y0));
            assert(!a.nodes[y0].cell);
        }
    }
}

/// An access through a tag of the allocation's tree that the tree rejects at `y0`.
pub proof fn lemma_xk_main(a: AbsState, d: XDrv, pend: u8, e: nat, wr: bool, y0: nat)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        xukn_inv(a, d),
        e < a.count,
        a.nodes[eff(a, e)].main,
        y0 < a.count,
        apply_step(a, local_set(a, eff(a, e)), foreign_set(a, eff(a, e)), y0, wr) is None,
        d.tags[y0 as int] == WATCHED_UNKNOWN_TAG || (xwhold(d, y0) && xexact(a, d, 0)),
    ensures
        kaccess(d.s, xtag(d, TPtr::Tag(e)), wr, true).0 != WATCHED_OK,
{
    let x = eff(a, e);
    let l = local_set(a, x);
    let f = foreign_set(a, x);
    lemma_xstr_get(a, d);
    if d.tags[y0 as int] == WATCHED_UNKNOWN_TAG {
        assert forall|t: nat| #[trigger] l.contains(t) implies (TPtr::Tag(e) is Tag && e < a.count
            && a.nodes[e].ancestors.contains(t)) || a.nodes[t].main by {
            lemma_main_sets(a, e, t);
        }
        lemma_xk_ukn(a, d, TPtr::Tag(e), wr, l, f, y0);
    } else {
        lemma_kfail_main(a, d, pend, e, wr, y0);
    }
}

/// An access through a pointer created from an integer that the tree rejects.
pub proof fn lemma_xk_int(a: AbsState, d: XDrv, wr: bool, y0: nat)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        xukn_inv(a, d),
        tree_access(a, TPtr::Int, wr) is Ub,
        y0 < a.count,
        ({
            let w = wild_access(a, ISet::empty(), None, wr);
            !wild_ub(a, ISet::empty(), None, wr) ==> apply_step(a, w.1, w.2, y0, wr) is None && (
            d.tags[y0 as int] == WATCHED_UNKNOWN_TAG || (xwhold(d, y0) && xexact(a, d, 0)))
        }),
    ensures
        kaccess(d.s, WATCHED_EXPOSED_TAG, wr, true).0 != WATCHED_OK,
{
    let w = wild_access(a, ISet::empty(), None, wr);
    if !wild_ub(a, ISet::empty(), None, wr) && d.tags[y0 as int] == WATCHED_UNKNOWN_TAG {
        assert forall|t: nat| #[trigger] w.1.contains(t) implies (TPtr::Int is Tag && false)
            || a.nodes[t].main by {}
        assert forall|t: nat| #[trigger] w.1.contains(t) || w.2.contains(t) implies !a.nodes[
            t].cell by {}
        lemma_xk_ukn(a, d, TPtr::Int, wr, w.1, w.2, y0);
        assert(xtag(d, TPtr::Int) == WATCHED_EXPOSED_TAG);
    } else {
        lemma_kfail_wild_int(a, d, wr, y0);
    }
}

/// An access through a tag of a wildcard tree that the tree rejects.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xk_wtag(a: AbsState, d: XDrv, e: nat, wr: bool, y0: nat, u: Option<nat>)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        xukn_inv(a, d),
        e < a.count,
        !a.nodes[eff(a, e)].main,
        tree_access(a, TPtr::Tag(e), wr) is Ub,
        y0 < a.count,
        ({
            let x = eff(a, e);
            let r = lowest(a, x);
            let own = tree_set(a, r);
            let w = wild_access(a, own, Some(r), wr);
            let ls = wild_src_sets(a, x, w.1, w.2);
            &&& (exists|v: nat| #[trigger] wmain_local(a, own, v, wr) && v > r) ==> u is Some
            &&& u is Some ==> xwhold(d, u->Some_0) && wmain_local(a, own, u->Some_0, wr)
                && u->Some_0 > r
            &&& !wild_ub(a, own, Some(r), wr) ==> apply_step(a, ls.0, ls.1, y0, wr) is None && (
            d.tags[y0 as int] == WATCHED_UNKNOWN_TAG || (xwhold(d, y0) && xexact(a, d, 0)))
        }),
    ensures
        kaccess(d.s, xtag(d, TPtr::Tag(e)), wr, true).0 != WATCHED_OK,
{
    hide(wild_access);
    let x = eff(a, e);
    let r = lowest(a, x);
    let own = tree_set(a, r);
    let w = wild_access(a, own, Some(r), wr);
    let ls = wild_src_sets(a, x, w.1, w.2);
    lemma_xstr_get(a, d);
    if !wild_ub(a, own, Some(r), wr) && d.tags[y0 as int] == WATCHED_UNKNOWN_TAG {
        assert forall|t: nat| #[trigger] ls.0.contains(t) implies (TPtr::Tag(e) is Tag && e < a.count
            && a.nodes[e].ancestors.contains(t)) || a.nodes[t].main by {
            reveal(wild_access);
            assert(t < a.count);
            lemma_main_sets(a, e, t);
        }
        assert forall|t: nat| #[trigger] ls.0.contains(t) || ls.1.contains(t) implies !a.nodes[
            t].cell by {
            reveal(wild_access);
        }
        lemma_xk_ukn(a, d, TPtr::Tag(e), wr, ls.0, ls.1, y0);
    } else {
        lemma_kfail_wild_tag(a, d, e, wr, y0, u);
    }
}

// =============================================================================================
// What the targets must be, case by case
// =============================================================================================

/// `T` at the tag of the last end before `kk` that changes `y0` (none if no end does).
pub open spec fn xwx_setup(evs: Seq<TEv>, kk: nat, y0: nat, tt: Option<nat>, tp: nat) -> bool {
    &&& tt is None ==> forall|m: int| 0 <= m < kk ==> !#[trigger] xchg(evs, m, y0)
    &&& tt is Some ==> tp < kk && evs[tp as int] == TEv::EndProt(tt->Some_0) && xchg(evs, tp as int,
        y0) && tt != Some(y0) && forall|m: int| tp < m < kk ==> !#[trigger] xchg(evs, m, y0)
}

/// The protector end at event `m` is a read: its tag is not Active.
pub open spec fn xrd(evs: Seq<TEv>, m: int) -> bool {
    tree_run(evs.take(m))->Ok_0.nodes[evs[m]->EndProt_0].perm != Perm::Active
}

/// `noexp`'s choice of `T` (`watched_knoexp.rs`): at the tag of the last write end before `kk`
/// that changes `y0`; the ends after it that change `y0` are reads.
pub open spec fn xwx_setup_r(evs: Seq<TEv>, kk: nat, y0: nat, tt: Option<nat>, tp: nat) -> bool {
    &&& tt is None ==> forall|m: int| 0 <= m < kk && #[trigger] xchg(evs, m, y0) ==> xrd(evs, m)
    &&& tt is Some ==> tp < kk && evs[tp as int] == TEv::EndProt(tt->Some_0) && xchg(evs, tp as int,
        y0) && tt != Some(y0) && forall|m: int| tp < m < kk && #[trigger] xchg(evs, m, y0) ==> xrd(
        evs, m)
}

/// Either choice of `T`; `noexp`'s only in runs without pointers created from integers.
pub open spec fn xwx_ok(evs: Seq<TEv>, kk: nat, y0: nat, tt: Option<nat>, tp: nat) -> bool {
    xwx_setup(evs, kk, y0, tt, tp) || (no_int(evs) && xwx_setup_r(evs, kk, y0, tt, tp))
}

/// The targets for an access `(p, w)` the tree rejects at event `kk`.
pub open spec fn xacc_tgt(evs: Seq<TEv>, kk: nat, p: TPtr, w: bool, y: Option<nat>, tt: Option<nat>,
    tp: nat) -> bool {
    let a = tree_run(evs.take(kk as int))->Ok_0;
    tree_access(a, p, w) is Unsup || match p {
        TPtr::Tag(e) => {
            let x = eff(a, e);
            if e >= a.count {
                true
            } else if a.nodes[x].main {
                y is Some && y->Some_0 < a.count && apply_step(a, local_set(a, x), foreign_set(a, x),
                    y->Some_0, w) is None && xwx_ok(evs, kk, y->Some_0, tt, tp)
            } else {
                let r = lowest(a, x);
                let own = tree_set(a, r);
                let wa = wild_access(a, own, Some(r), w);
                let ls = wild_src_sets(a, x, wa.1, wa.2);
                if wild_ub(a, own, Some(r), w) {
                    &&& tt is None
                    &&& (exists|v: nat| #[trigger] wmain_local(a, own, v, w) && v > r) ==> y is Some
                    &&& y is Some ==> wmain_local(a, own, y->Some_0, w) && y->Some_0 > r
                } else {
                    y is Some && y->Some_0 < a.count && apply_step(a, ls.0, ls.1, y->Some_0, w)
                        is None && xwx_ok(evs, kk, y->Some_0, tt, tp)
                }
            }
        },
        TPtr::Int => {
            let wa = wild_access(a, ISet::empty(), None, w);
            !wild_ub(a, ISet::empty(), None, w) ==> y is Some && y->Some_0 < a.count && apply_step(a,
                wa.1, wa.2, y->Some_0, w) is None && xwx_ok(evs, kk, y->Some_0, tt, tp)
        },
        TPtr::Unknown => true,
    }
}

/// An access the tree rejects at the failing event: the instance's code reports it or gives up.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xfin_acc(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    kk: nat, p: TPtr, w: bool, y: Option<nat>, tt: Option<nat>, tp: nat)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        kk < evs.len(),
        tree_ok(evs.take(kk as int)),
        forall|m: int| 0 <= m < kk ==> #[trigger] codes[m] == WATCHED_OK,
        xtargets(ch, y, tt),
        y is Some ==> y->Some_0 != 0,
        tt is Some ==> tt->Some_0 != 0,
        !(tree_access(tree_run(evs.take(kk as int))->Ok_0, p, w) is Ok),
        xacc_tgt(evs, kk, p, w, y, tt, tp),
        !(evs[kk as int] is EndProt),
    ensures
        kaccess(tr[kk as int].s, xtag(tr[kk as int], p), w, true).0 != WATCHED_OK,
{
    let a = tree_run(evs.take(kk as int))->Ok_0;
    let d = tr[kk as int];
    let pend = lemma_xk_state(ch, evs, tr, codes, kk, y, tt);
    lemma_xstr_get(a, d);
    assert(ti(a));
    if tree_access(a, p, w) is Unsup {
        lemma_kfail_unsup(a, d, p, w);
    } else {
        // With no pending conflict (the failing event is an access).
        lemma_xprel_pend0(a, d, pend, evs[kk as int]);
        match p {
            TPtr::Tag(e) => {
                assert(e < a.count);
                let x = eff(a, e);
                lemma_main_sets(a, e, e);
                if a.nodes[x].main {
                    let y0 = y->Some_0;
                    lemma_xk_target(ch, evs, tr, codes, kk, y0, tt, tp, local_set(a, x), foreign_set(
                        a, x), w);
                    lemma_xk_main(a, d, pend, e, w, y0);
                } else {
                    let r = lowest(a, x);
                    let own = tree_set(a, r);
                    if wild_ub(a, own, Some(r), w) {
                        if y is Some {
                            let v = y->Some_0;
                            lemma_xk_known_main(a, d, v);
                            assert(xwhold(d, v));
                        }
                        lemma_xk_wtag(a, d, e, w, 0, y);
                    } else {
                        let wa = wild_access(a, own, Some(r), w);
                        let ls = wild_src_sets(a, x, wa.1, wa.2);
                        let y0 = y->Some_0;
                        lemma_xk_target(ch, evs, tr, codes, kk, y0, tt, tp, ls.0, ls.1, w);
                        lemma_xk_wtag(a, d, e, w, y0, None);
                    }
                }
            },
            TPtr::Int => {
                let wa = wild_access(a, ISet::empty(), None, w);
                if !wild_ub(a, ISet::empty(), None, w) {
                    let y0 = y->Some_0;
                    lemma_xk_target(ch, evs, tr, codes, kk, y0, tt, tp, wa.1, wa.2, w);
                    lemma_xk_int(a, d, w, y0);
                } else {
                    lemma_xk_int(a, d, w, 0);
                }
            },
            TPtr::Unknown => {},
        }
    }
}

/// No pending conflict at an access (the relation is the one with `pend == 0`).
pub proof fn lemma_xprel_pend0(a: AbsState, d: XDrv, pend: u8, ev: TEv)
    requires
        xprel(a, d, pend),
        !(ev is EndProt) ==> pend == 0u8,
        !(ev is EndProt),
    ensures
        xprel(a, d, 0u8),
{
}

/// A tag of the allocation's tree that `W` targets is held by `W` (the code never loses it).
pub proof fn lemma_xk_known_main(a: AbsState, d: XDrv, v: nat)
    requires
        xrel(a, d),
        xhold_inv(a, d, Some(v), None) || true,
        v < a.count,
        a.nodes[v].main,
        !a.nodes[v].cell,
    ensures
        d.tags[v as int] != WATCHED_UNKNOWN_TAG,
{
    lemma_xstr_get(a, d);
    assert(xtag_ok(a, d, v));
}

/// The target `y0` of an access the tree rejects: either the code lost it, or `W` holds it
/// exactly.
pub proof fn lemma_xk_target(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    kk: nat, y0: nat, tt: Option<nat>, tp: nat, l: ISet<nat>, f: ISet<nat>, w: bool)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        kk < evs.len(),
        tree_ok(evs.take(kk as int)),
        forall|m: int| 0 <= m < kk ==> #[trigger] codes[m] == WATCHED_OK,
        xtargets(ch, Some(y0), tt),
        y0 < tree_run(evs.take(kk as int))->Ok_0.count,
        tt is Some ==> tt->Some_0 != 0,
        apply_step(tree_run(evs.take(kk as int))->Ok_0, l, f, y0, w) is None,
        forall|t: nat| #[trigger] l.contains(t) || f.contains(t) ==> !tree_run(evs.take(
            kk as int))->Ok_0.nodes[t].cell,
        xwx_ok(evs, kk, y0, tt, tp),
        !(evs[kk as int] is EndProt),
    ensures
        tr[kk as int].tags[y0 as int] == WATCHED_UNKNOWN_TAG || (xwhold(tr[kk as int], y0) && xexact(
            tree_run(evs.take(kk as int))->Ok_0, tr[kk as int], 0)),
{
    let a = tree_run(evs.take(kk as int))->Ok_0;
    lemma_apply_step(a, l, f, y0, w);
    assert(!a.nodes[y0].cell);
    lemma_root_run(evs.take(kk as int));
    lemma_root_step_ok(a, l, f, w);
    assert(y0 != 0);
    if tr[kk as int].tags[y0 as int] != WATCHED_UNKNOWN_TAG {
        if xwx_setup(evs, kk, y0, tt, tp) {
            lemma_xwexact_at(ch, evs, tr, codes, kk, y0, tt, tp);
        } else {
            lemma_xwexact_at_r(ch, evs, tr, codes, kk, y0, tt, tp);
        }
    }
}

/// A protector end the tree rejects at the failing event: the instance's code reports it or gives
/// up.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xfin_end(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    kk: nat, t: nat, y: Option<nat>, tt: Option<nat>)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        kk < evs.len(),
        tree_ok(evs.take(kk as int)),
        forall|m: int| 0 <= m < kk ==> #[trigger] codes[m] == WATCHED_OK,
        xtargets(ch, y, tt),
        y is Some ==> y->Some_0 != 0,
        tt is Some ==> tt->Some_0 != 0,
        evs[kk as int] == TEv::EndProt(t),
        ({
            let a = tree_run(evs.take(kk as int))->Ok_0;
            &&& t < a.count && end_cond(a.nodes[t])
            &&& !a.nodes[t].main ==> y == Some(t)
            &&& a.nodes[t].main ==> tt == Some(t) && y is Some && apply_step(a, local_set(a, t),
                end_foreign(a, t), y->Some_0, a.nodes[t].perm == Perm::Active) is None
        }),
    ensures
        codes[kk as int] != WATCHED_OK,
{
    let a = tree_run(evs.take(kk as int))->Ok_0;
    let d = tr[kk as int];
    let pend = lemma_xk_state(ch, evs, tr, codes, kk, y, tt);
    lemma_xstr_get(a, d);
    lemma_klost(d.s);
    assert(codes[kk as int] == kend(d.s, d.tags[t as int]).0);
    if !a.nodes[t].main {
        if d.tags[t as int] == WATCHED_UNKNOWN_TAG {
            assert(d.s.lost);
        }
        lemma_kfail_end_unsup(a, d, pend, t);
    } else if !d.s.lost {
        let y0 = y->Some_0;
        let l = local_set(a, t);
        let f = end_foreign(a, t);
        let wr = a.nodes[t].perm == Perm::Active;
        assert(xtag_ok(a, d, t));
        assert(xthold(d, t));
        lemma_apply_step(a, l, f, y0, wr);
        assert(y0 < a.count) by {
            reveal(end_foreign);
        }
        if d.tags[y0 as int] == WATCHED_UNKNOWN_TAG {
            // The code lost `y0`: it is not of the allocation's tree, so the end's access is
            // foreign to it, which fails only on a protected initialized tag.
            assert(xtag_ok(a, d, y0));
            reveal(end_foreign);
            if l.contains(y0) {
                lemma_ti_pair(a, t, y0);
            }
            assert(!a.nodes[y0].cell);
        }
        assert(xwhold(d, y0)) by {
            reveal(end_foreign);
        }
        lemma_kfail_end_apply(a, d, pend, t, y0);
    }
}

/// A deallocation whose write the tree accepts but whose strong protector check fails.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xfin_strong(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    kk: nat, p: TPtr, z: nat)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        kk < evs.len(),
        tree_ok(evs.take(kk as int)),
        forall|m: int| 0 <= m < kk ==> #[trigger] codes[m] == WATCHED_OK,
        xtargets(ch, Some(z), None),
        z != 0,
        evs[kk as int] == TEv::Dealloc(p),
        tree_access(tree_run(evs.take(kk as int))->Ok_0, p, true) is Ok,
        ({
            let m = tree_access(tree_run(evs.take(kk as int))->Ok_0, p, true)->Ok_0;
            z < m.count && m.nodes[z].protected && m.nodes[z].strong && m.nodes[z].initialized
                && !m.nodes[z].cell
        }),
    ensures
        codes[kk as int] != WATCHED_OK,
{
    hide(kaccess);
    hide(tree_access);
    let a = tree_run(evs.take(kk as int))->Ok_0;
    let d = tr[kk as int];
    let pend = lemma_xk_state(ch, evs, tr, codes, kk, Some(z), None);
    lemma_xstr_get(a, d);
    lemma_klost(d.s);
    lemma_xprel_pend0(a, d, pend, evs[kk as int]);
    assert(codes[kk as int] == kdealloc(d.s, xtag(d, p), true).0);
    let m = tree_access(a, p, true)->Ok_0;
    lemma_access_tshape(a, p, true);
    lemma_access_init_local(a, p, true);
    assert(same_shape(m.nodes[z], a.nodes[z]));
    if kaccess(d.s, xtag(d, p), true, true).0 != WATCHED_OK {
        assert(kdealloc(d.s, xtag(d, p), true).0 == kaccess(d.s, xtag(d, p), true, true).0) by {
            reveal(kdealloc);
        }
    } else if d.tags[z as int] == WATCHED_UNKNOWN_TAG {
        // The code lost `z`: protected and initialized only after `lost`, or through this
        // access, whose tag is then lost too.
        assert(!d.s.lost);
        assert(a.nodes[z].protected);
        if !a.nodes[z].initialized {
            assert(xtag_ok(a, d, z));
            assert(!a.nodes[z].main);
            let q = p->Tag_0;
            assert(d.tags[q as int] == WATCHED_UNKNOWN_TAG);
            lemma_kaccess_unknown(d.s, true);
        }
    } else {
        assert(xwhold(d, z));
        lemma_kfail_strong(a, d, p, z);
    }
}

// =============================================================================================
// Choosing the targets
// =============================================================================================

/// `T` at the last end before `kk` that changes `y0`.
/// `W`'s and `T`'s targets are not `Cell`s: a `Cell` sees no access and has no protector.
pub open spec fn xtgt_ok(evs: Seq<TEv>, kk: nat, y: Option<nat>, tt: Option<nat>) -> bool {
    let a = tree_run(evs.take(kk as int))->Ok_0;
    &&& y is Some && y->Some_0 < a.count ==> !a.nodes[y->Some_0].cell
    &&& tt is Some && tt->Some_0 < a.count ==> !a.nodes[tt->Some_0].cell
}

/// A `Cell` takes no transition.
pub proof fn lemma_apply_cell(a: AbsState, l: ISet<nat>, f: ISet<nat>, y: nat, w: bool)
    requires
        a.nodes[y].cell,
        !l.contains(y),
        !f.contains(y),
    ensures
        apply_step(a, l, f, y, w) is Some,
{
}

/// The tag a protector end changes is not a `Cell` (`T`'s target from `lemma_xsel_t`).
pub proof fn lemma_xtt_nocell(evs: Seq<TEv>, kk: nat, tt: Option<nat>, tp: nat)
    requires
        kk <= evs.len(),
        tree_ok(evs.take(kk as int)),
        xtt_prot(evs, kk, tt, tp),
    ensures
        tt is Some ==> tt->Some_0 < tree_run(evs.take(kk as int))->Ok_0.count && !tree_run(
            evs.take(kk as int))->Ok_0.nodes[tt->Some_0].cell,
{
    if tt is Some {
        let t = tt->Some_0;
        lemma_tree_take_ok(evs, tp as int, kk as int);
        let atp = tree_run(evs.take(tp as int))->Ok_0;
        lemma_ti_run(evs.take(tp as int));
        assert(atp.nodes[t].ancestors.contains(t)) by {
            reveal(ti);
        }
        lemma_ti_pair(atp, t, t);
        lemma_cell_run(evs, tp, kk, t);
    }
}

pub proof fn lemma_xsel_t(evs: Seq<TEv>, kk: nat, y0: nat) -> (r: (Option<nat>, nat))
    requires
        kk <= evs.len(),
        tree_ok(evs.take(kk as int)),
    ensures
        xwx_setup(evs, kk, y0, r.0, r.1),
        xtt_prot(evs, kk, r.0, r.1),
        r.0 is Some ==> r.0->Some_0 != 0,
{
    let pr = |m: int| xchg(evs, m, y0);
    let li = lemma_last_index(pr, kk as int);
    if li is Some {
        let ms = li->Some_0;
        let t = evs[ms]->EndProt_0;
        let am = tree_run(evs.take(ms))->Ok_0;
        lemma_tree_take_ok(evs, ms, kk as int);
        assert(xchg(evs, ms, y0));
        // A change means the end applies: `t` is protected.
        assert(t < am.count && end_cond(am.nodes[t]) && am.nodes[t].main);
        lemma_root_run(evs.take(ms));
        assert(t != 0);
        assert forall|m: int| ms < m < kk implies !#[trigger] xchg(evs, m, y0) by {
            assert(!pr(m));
        }
        (Some(t), ms as nat)
    } else {
        assert forall|m: int| 0 <= m < kk implies !#[trigger] xchg(evs, m, y0) by {
            assert(!pr(m));
        }
        (None, 0nat)
    }
}

/// The targets for an access `(p, w)` the tree rejects at `kk`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xsel_acc(evs: Seq<TEv>, kk: nat, p: TPtr, w: bool) -> (r: (Option<nat>,
    Option<nat>, nat))
    requires
        kk <= evs.len(),
        tree_ok(evs.take(kk as int)),
        !(tree_access(tree_run(evs.take(kk as int))->Ok_0, p, w) is Ok),
    ensures
        xacc_tgt(evs, kk, p, w, r.0, r.1, r.2),
        xtt_prot(evs, kk, r.1, r.2),
        r.0 is Some ==> r.0->Some_0 != 0,
        r.1 is Some ==> r.1->Some_0 != 0,
        r.0 is Some && r.1 is Some ==> r.0 != r.1,
        xtgt_ok(evs, kk, r.0, r.1),
{
    hide(wild_access);
    let a = tree_run(evs.take(kk as int))->Ok_0;
    lemma_ti_run(evs.take(kk as int));
    lemma_root_run(evs.take(kk as int));
    if tree_access(a, p, w) is Unsup {
        return (None, None, 0nat);
    }
    match p {
        TPtr::Tag(e) => {
            if e >= a.count {
                (None, None, 0nat)
            } else {
                let x = eff(a, e);
                lemma_main_sets(a, e, e);
                if a.nodes[x].main {
                    let l = local_set(a, x);
                    let f = foreign_set(a, x);
                    lemma_tapply(a, l, f, w);
                    assert(tree_access(a, p, w) == opt_out(tapply(a, l, f, w)));
                    assert(!(tapply(a, l, f, w) is Some));
                    assert(exists|y0: nat| y0 < a.count && !(#[trigger] apply_step(a, l, f, y0, w)
                        is Some));
                    let y0 = choose|y0: nat| y0 < a.count && !(#[trigger] apply_step(a, l, f, y0, w)
                        is Some);
                    lemma_root_step_ok(a, l, f, w);
                    let tsel = lemma_xsel_t(evs, kk, y0);
                    lemma_xtt_nocell(evs, kk, tsel.0, tsel.1);
                    if a.nodes[y0].cell {
                        lemma_apply_cell(a, l, f, y0, w);
                    }
                    (Some(y0), tsel.0, tsel.1)
                } else {
                    let r = lowest(a, x);
                    let own = tree_set(a, r);
                    reveal(tree_wild);
                    if wild_ub(a, own, Some(r), w) {
                        if exists|v: nat| #[trigger] wmain_local(a, own, v, w) && v > r {
                            let v = choose|v: nat| #[trigger] wmain_local(a, own, v, w) && v > r;
                            (Some(v), None, 0nat)
                        } else {
                            (None, None, 0nat)
                        }
                    } else {
                        lemma_wild_code(a, own, Some(r), w);
                        let wa = wild_access(a, own, Some(r), w);
                        let ls = wild_src_sets(a, x, wa.1, wa.2);
                        lemma_tapply(a, ls.0, ls.1, w);
                        assert(tree_access(a, p, w) == tree_wild(a, Some(x), w));
                        assert(!(tapply(a, ls.0, ls.1, w) is Some));
                        assert(exists|y0: nat| y0 < a.count && !(#[trigger] apply_step(a, ls.0,
                            ls.1, y0, w) is Some));
                        let y0 = choose|y0: nat| y0 < a.count && !(#[trigger] apply_step(a, ls.0,
                            ls.1, y0, w) is Some);
                        lemma_root_step_ok(a, ls.0, ls.1, w);
                        let tsel = lemma_xsel_t(evs, kk, y0);
                        lemma_xtt_nocell(evs, kk, tsel.0, tsel.1);
                        if a.nodes[y0].cell {
                            reveal(wild_access);
                            lemma_apply_cell(a, ls.0, ls.1, y0, w);
                        }
                        (Some(y0), tsel.0, tsel.1)
                    }
                }
            }
        },
        TPtr::Int => {
            reveal(tree_wild);
            if wild_ub(a, ISet::empty(), None, w) {
                (None, None, 0nat)
            } else {
                lemma_wild_code(a, ISet::empty(), None, w);
                let wa = wild_access(a, ISet::empty(), None, w);
                lemma_tapply(a, wa.1, wa.2, w);
                assert(!(tapply(a, wa.1, wa.2, w) is Some));
                assert(exists|y0: nat| y0 < a.count && !(#[trigger] apply_step(a, wa.1, wa.2, y0, w)
                    is Some));
                let y0 = choose|y0: nat| y0 < a.count && !(#[trigger] apply_step(a, wa.1, wa.2, y0, w)
                    is Some);
                lemma_root_step_ok(a, wa.1, wa.2, w);
                let tsel = lemma_xsel_t(evs, kk, y0);
                lemma_xtt_nocell(evs, kk, tsel.0, tsel.1);
                if a.nodes[y0].cell {
                    reveal(wild_access);
                    lemma_apply_cell(a, wa.1, wa.2, y0, w);
                }
                (Some(y0), tsel.0, tsel.1)
            }
        },
        TPtr::Unknown => (None, None, 0nat),
    }
}

/// The targets for the failing event `kk`, whatever it is.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_xselect(evs: Seq<TEv>, kk: nat) -> (r: (Option<nat>, Option<nat>, nat))
    requires
        kk < evs.len(),
        tree_ok(evs.take(kk as int)),
        !(tree_step(tree_run(evs.take(kk as int))->Ok_0, evs[kk as int]) is Ok),
    ensures
        xsel_ok(evs, kk, r.0, r.1, r.2),
{
    hide(tree_access);
    let a = tree_run(evs.take(kk as int))->Ok_0;
    lemma_ti_run(evs.take(kk as int));
    lemma_root_run(evs.take(kk as int));
    match evs[kk as int] {
        TEv::EndProt(t) => {
            assert(t < a.count && end_cond(a.nodes[t]));
            if !a.nodes[t].main {
                (Some(t), None, 0nat)
            } else {
                let l = local_set(a, t);
                let f = end_foreign(a, t);
                let wr = a.nodes[t].perm == Perm::Active;
                lemma_tapply(a, l, f, wr);
                assert(!(tapply(a, l, f, wr) is Some));
                assert(exists|y0: nat| y0 < a.count && !(#[trigger] apply_step(a, l, f, y0, wr)
                    is Some));
                let y0 = choose|y0: nat| y0 < a.count && !(#[trigger] apply_step(a, l, f, y0, wr)
                    is Some);
                lemma_root_step_ok(a, l, f, wr);
                // The ended tag accepts its own end's access.
                assert(y0 != t) by {
                    lemma_apply_step(a, l, f, t, wr);
                    reveal(ti);
                    assert(a.nodes[t].ancestors.contains(t));
                    assert(l.contains(t));
                }
                if a.nodes[y0].cell {
                    reveal(end_foreign);
                    lemma_apply_cell(a, l, f, y0, wr);
                }
                (Some(y0), Some(t), kk)
            }
        },
        TEv::Access(p, wr) => lemma_xsel_acc(evs, kk, p, wr),
        TEv::Retag(p, g) => {
            assert(g.covers && !new_is_cell(g));
            lemma_xsel_acc(evs, kk, p, false)
        },
        TEv::Dealloc(p) => {
            if tree_access(a, p, true) is Ok {
                let m = tree_access(a, p, true)->Ok_0;
                assert(strong_ub(m));
                let z = choose|z: nat| z < m.count && {
                    let n = #[trigger] m.nodes[z];
                    n.protected && n.strong && n.initialized && !n.cell
                };
                lemma_access_init_local(a, p, true);
                assert(z != 0) by {
                    assert(m.nodes[0nat].protected == a.nodes[0nat].protected);
                }
                lemma_access_tshape(a, p, true);
                assert(same_shape(m.nodes[z], a.nodes[z]));
                (Some(z), None, 0nat)
            } else {
                lemma_xsel_acc(evs, kk, p, true)
            }
        },
        TEv::Expose(p) => {
            (None, None, 0nat)
        },
    }
}

/// The targets fit the failing event.
pub open spec fn xsel_ok(evs: Seq<TEv>, kk: nat, y: Option<nat>, tt: Option<nat>, tp: nat) -> bool {
    let a = tree_run(evs.take(kk as int))->Ok_0;
    &&& y is Some ==> y->Some_0 != 0
    &&& tt is Some ==> tt->Some_0 != 0
    &&& y is Some && tt is Some ==> y != tt
    &&& xtt_prot(evs, kk, tt, tp)
    &&& xtgt_ok(evs, kk, y, tt)
    &&& match evs[kk as int] {
        TEv::EndProt(t) => {
            &&& t < a.count && end_cond(a.nodes[t])
            &&& !a.nodes[t].main ==> y == Some(t)
            &&& a.nodes[t].main ==> tt == Some(t) && y is Some && apply_step(a, local_set(a, t),
                end_foreign(a, t), y->Some_0, a.nodes[t].perm == Perm::Active) is None
        },
        TEv::Access(p, wr) => !(tree_access(a, p, wr) is Ok) && xacc_tgt(evs, kk, p, wr, y, tt, tp),
        TEv::Retag(p, g) => g.covers && !new_is_cell(g) && !(tree_access(a, p, false) is Ok)
            && xacc_tgt(evs, kk, p, false, y, tt, tp),
        TEv::Dealloc(p) => if tree_access(a, p, true) is Ok {
            let m = tree_access(a, p, true)->Ok_0;
            &&& tt is None
            &&& y is Some
            &&& y->Some_0 < m.count
            &&& m.nodes[y->Some_0].protected && m.nodes[y->Some_0].strong
                && m.nodes[y->Some_0].initialized && !m.nodes[y->Some_0].cell
        } else {
            xacc_tgt(evs, kk, p, true, y, tt, tp)
        },
        TEv::Expose(p) => false,
    }
}

// =============================================================================================
// Theorem 19
// =============================================================================================

/// The instance with the choices `ch` reports at event `m` of `evs`, after accepting every
/// earlier event: its run up to `m` exists (from the initial state `d0`) and its verdict at `m`
/// is not OK.
pub open spec fn xreport(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv) -> bool {
    &&& m < evs.len()
    &&& xtrace(ch, evs.take(m as int + 1), tr, codes)
    &&& tr[0] == d0
    &&& codes[m as int] != WATCHED_OK
    &&& forall|q: int| 0 <= q < m ==> #[trigger] codes[q] == WATCHED_OK
}

/// Theorem 19 (no missed failure, with pointers created from integers). Take a run of events
/// that follows Kani's frames (A5), which the tree accepts up to its last event and rejects at
/// its last event (undefined behavior, or a case the tree's checks do not decide). Then for any
/// start of the code (any number of exposure slots, with or without `note_exposed`), some
/// choice of the slots gives an instance whose run exists and reports at that event or before
/// it (undefined behavior, or a fail-closed code): `W` at the violating tag, `T` at the
/// protector end that last changed it or at the failing end, and the exposure slots at the first
/// tags exposed.
pub proof fn theorem_kcomplete(evs: Seq<TEv>, d0: XDrv)
    requires
        xinit(d0),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
    ensures
        exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
            #[trigger] xreport(ch, evs, tr, codes, m, d0),
{
    let kk = (evs.len() - 1) as nat;
    assert(evs.drop_last() =~= evs.take(kk as int));
    assert(evs.take(kk as int + 1) =~= evs);
    let a = tree_run(evs.take(kk as int))->Ok_0;
    let ev = evs[kk as int];
    assert(evs.last() == ev);
    assert(tree_run(evs) == tree_step(a, ev));
    assert(!(tree_step(a, ev) is Ok));
    let sel = lemma_xselect(evs, kk);
    let y = sel.0;
    let tt = sel.1;
    let tp = sel.2;
    let r = lemma_xbuild(evs, kk, d0, y, tt, tp, kk);
    let sl = xsl(evs, kk, d0.s.exposed_values, y, tt, d0.s.expose_slots);
    let ch = xch(y, tt, sl);
    let (fail, m, tr, codes) = r;
    if fail {
        assert(xreport(ch, evs, tr, codes, m, d0));
    } else {
        // The failing event: not an exposure, so the code takes it.
        assert(!(ev is Expose));
        let d = tr[kk as int];
        let nx = xnext(ch, d, ev);
        lemma_xnext_step(ch, d, ev);
        assert(evs.take(kk as int).len() == kk);
        lemma_xtrace_push(ch, evs.take(kk as int), tr, codes, ev, nx.0, nx.1);
        assert(evs.take(kk as int).push(ev) =~= evs);
        let tr2 = tr.push(nx.1);
        let codes2 = codes.push(nx.0);
        assert(xtrace(ch, evs, tr2, codes2));
        assert(forall|q: int| 0 <= q < kk ==> #[trigger] codes2[q] == WATCHED_OK) by {
            assert forall|q: int| 0 <= q < kk implies #[trigger] codes2[q] == WATCHED_OK by {
                assert(codes2[q] == codes[q]);
            }
        }
        assert(tr2[kk as int] == d);
        assert(codes2[kk as int] == nx.0);
        lemma_xsl_props(evs, kk, d0.s.exposed_values, y, tt, d0.s.expose_slots);
        lemma_xch_targets(y, tt, sl);
        lemma_xfinal(ch, evs, tr2, codes2, kk, y, tt, tp);
        assert(xreport(ch, evs, tr2, codes2, kk, d0));
    }
}

/// The failing event, with the targets `xselect` chose: the instance's verdict is not OK.
pub proof fn lemma_xfinal(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    kk: nat, y: Option<nat>, tt: Option<nat>, tp: nat)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        kk < evs.len(),
        tree_ok(evs.take(kk as int)),
        forall|m: int| 0 <= m < kk ==> #[trigger] codes[m] == WATCHED_OK,
        xtargets(ch, y, tt),
        xsel_ok(evs, kk, y, tt, tp),
    ensures
        codes[kk as int] != WATCHED_OK,
{
    hide(kaccess);
    hide(kdealloc);
    hide(tree_access);
    let a = tree_run(evs.take(kk as int))->Ok_0;
    let d = tr[kk as int];
    assert(xstep(ch, tr[kk as int], evs[kk as int], codes[kk as int], tr[kk as int + 1]));
    match evs[kk as int] {
        TEv::EndProt(t) => {
            lemma_xfin_end(ch, evs, tr, codes, kk, t, y, tt);
        },
        TEv::Access(p, wr) => {
            lemma_xfin_acc(ch, evs, tr, codes, kk, p, wr, y, tt, tp);
        },
        TEv::Retag(p, g) => {
            lemma_xfin_acc(ch, evs, tr, codes, kk, p, false, y, tt, tp);
        },
        TEv::Dealloc(p) => {
            if tree_access(a, p, true) is Ok {
                let m = tree_access(a, p, true)->Ok_0;
                lemma_xfin_strong(ch, evs, tr, codes, kk, p, y->Some_0);
            } else {
                lemma_xfin_acc(ch, evs, tr, codes, kk, p, true, y, tt, tp);
                assert(kdealloc(d.s, xtag(d, p), true).0 == kaccess(d.s, xtag(d, p), true, true).0) by {
                    reveal(kdealloc);
                }
            }
        },
        TEv::Expose(p) => {},
    }
}

} // verus!
