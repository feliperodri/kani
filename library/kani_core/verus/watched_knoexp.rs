// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! `noexp`'s remainder. In units without pointers
//! created from integers, Kani's `noexp` option gives the harness no exposure slot (`k = 0`) and
//! lets `T` hold only mutable references and `Box`es (a shared reference that chose `T` fills
//! no slot). Theorem 20 (`theorem_kcomplete_noexp`): in runs without pointers created from
//! integers, such an instance still reports every violation the tree sees, at it or before it.
//!
//! Theorem 19 puts `T` at the last protector end that changes `W`'s tag. The end of a shared
//! reference is a read (a shared reference is never Active), and a read end changes another tag
//! only by making a protected Reserved conflicted (`lemma_read_end_change`). Here `T` is at the
//! last such end that is a write (`xwx_setup_r`); the conflicts that the read ends after it give
//! `W`'s tag are pending until that tag's own end, in the same return (A5), so `W` is exact at
//! every event that is not a protector end (`lemma_xwexact_at_r`). A write end is the end of an
//! Active tag, which no shared retag creates (`lemma_fd_run`): `T` never holds a shared
//! reference (`xnoexp`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, cand_fn, unprotect_fn, slot_empty_fn, WATCHED_OK,
    WATCHED_EXPOSED_TAG, WATCHED_UNKNOWN_TAG, WATCHED_OTHER_TAG, WATCHED_UNKNOWN,
};
use crate::watched_compose::{
    slot_perm, slot_node, slot_ok, kind_of, no_int, no_int_ev, lemma_slot_check, lemma_slot_step,
    lemma_slot_unprotect, lemma_slot_none,
};
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kwild::*;
use crate::watched_kperm::*;
use crate::watched_kalarm::*;
use crate::watched_kcomplete::*;
use crate::watched_kinst::*;
use crate::watched_kinst::xchg;
use crate::watched_kcompose::{lemma_kend_parts, kpick, lemma_m6_bit6};

verus! {

// =============================================================================================
// The tree without pointers created from integers
// =============================================================================================

/// Every tag is in the allocation's tree.
pub open spec fn all_main(a: AbsState) -> bool {
    forall|x: nat| x < a.count ==> #[trigger] a.nodes[x].main
}

/// A step without a pointer created from an integer keeps every tag in the allocation's tree.
pub proof fn lemma_step_main(a: AbsState, ev: TEv)
    requires
        ti(a),
        all_main(a),
        no_int_ev(ev),
        tree_step(a, ev) is Ok,
    ensures
        all_main(tree_step(a, ev)->Ok_0),
{
    hide(tree_access);
    let b = tree_step(a, ev)->Ok_0;
    match ev {
        TEv::Access(p, wr) => {
            lemma_access_tshape(a, p, wr);
            assert forall|x: nat| x < b.count implies #[trigger] b.nodes[x].main by {
                assert(same_shape(b.nodes[x], a.nodes[x]));
            }
        },
        TEv::Dealloc(p) => {
            assert(tree_access(a, p, true) is Ok);
            lemma_access_tshape(a, p, true);
            assert forall|x: nat| x < b.count implies #[trigger] b.nodes[x].main by {
                assert(same_shape(b.nodes[x], a.nodes[x]));
            }
        },
        TEv::EndProt(t) => {
            lemma_end_tshape(a, t);
            assert forall|x: nat| x < b.count implies #[trigger] b.nodes[x].main by {
                assert(same_shape(b.nodes[x], a.nodes[x]));
            }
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
            }
            assert(forall|x: nat| x < c.count ==> #[trigger] c.nodes[x].main) by {
                assert forall|x: nat| x < c.count implies #[trigger] c.nodes[x].main by {
                    if rd {
                        assert(same_shape(c.nodes[x], a.nodes[x]));
                    }
                }
            }
            assert(b == tree_new_tag(c, p, g));
            lemma_new_tag_tree(c, p, g);
            assert forall|x: nat| x < b.count implies #[trigger] b.nodes[x].main by {
                if x < c.count {
                    assert(b.nodes[x] == c.nodes[x]);
                } else {
                    match p {
                        TPtr::Tag(q) => {
                            assert(q < c.count);
                            assert(b.nodes[x] == new_node(c, Some(q), c.count, g));
                        },
                        _ => {},
                    }
                }
            }
        },
    }
}

/// Without pointers created from integers, every tag is in the allocation's tree.
pub proof fn lemma_noint_main(evs: Seq<TEv>)
    requires
        no_int(evs),
        tree_ok(evs),
    ensures
        all_main(tree_run(evs)->Ok_0),
    decreases evs.len(),
{
    if evs.len() == 0 {
        let a = tree_init();
        assert(a.nodes[0nat] == root_node());
    } else {
        let pre = evs.drop_last();
        assert(no_int(pre)) by {
            assert forall|i: int| 0 <= i < pre.len() implies #[trigger] no_int_ev(pre[i]) by {
                assert(pre[i] == evs[i]);
            }
        }
        lemma_tree_prefix(evs);
        lemma_noint_main(pre);
        lemma_ti_run(pre);
        assert(no_int_ev(evs[evs.len() - 1]));
        lemma_step_main(tree_run(pre)->Ok_0, evs.last());
    }
}

/// The prefixes of a run without pointers created from integers have none either.
pub proof fn lemma_noint_take(evs: Seq<TEv>, k: int)
    requires
        no_int(evs),
        0 <= k <= evs.len(),
    ensures
        no_int(evs.take(k)),
{
    assert forall|i: int| 0 <= i < evs.take(k).len() implies #[trigger] no_int_ev(evs.take(k)[i]) by {
        assert(evs.take(k)[i] == evs[i]);
    }
}

// ---------------------------------------------------------------------------------------------
// A shared reference is never Active
// ---------------------------------------------------------------------------------------------

/// Frozen or Disabled.
pub open spec fn wfd(n: WNode) -> bool {
    n.perm == Perm::Frozen || n.perm == Perm::Disabled
}

pub proof fn lemma_wfd_kstep(n: WNode, k: K, wr: bool)
    requires
        wfd(n),
        kstep(n, k, wr) is Some,
    ensures
        wfd(kstep(n, k, wr)->Some_0),
{
}

pub proof fn lemma_wfd_unprotect(n: WNode)
    requires
        wfd(n),
    ensures
        wfd(w_unprotect(n)),
{
}

/// An access keeps every Frozen or Disabled tag so.
pub proof fn lemma_wfd_tapply(a: AbsState, l: ISet<nat>, f: ISet<nat>, wr: bool, y: nat)
    requires
        tapply(a, l, f, wr) is Some,
        y < a.count,
        wfd(of_node(a.nodes[y])),
    ensures
        wfd(of_node(tapply(a, l, f, wr)->Some_0.nodes[y])),
{
    lemma_xtree_step(a, l, f, wr, y);
    lemma_wfd_kstep(of_node(a.nodes[y]), kof(l, f, y), wr);
}

/// A step without a pointer created from an integer keeps every Frozen or Disabled tag so.
pub proof fn lemma_step_wfd(a: AbsState, ev: TEv, y: nat)
    requires
        ti(a),
        all_main(a),
        no_int_ev(ev),
        tree_step(a, ev) is Ok,
        y < a.count,
        wfd(of_node(a.nodes[y])),
    ensures
        y < tree_step(a, ev)->Ok_0.count,
        wfd(of_node(tree_step(a, ev)->Ok_0.nodes[y])),
{
    let b = tree_step(a, ev)->Ok_0;
    match ev {
        TEv::Access(p, wr) => {
            lemma_xacc_noint(a, p, wr, y);
        },
        TEv::Dealloc(p) => {
            assert(tree_access(a, p, true) is Ok);
            lemma_xacc_noint(a, p, true, y);
        },
        TEv::EndProt(t) => {
            if t < a.count && end_cond(a.nodes[t]) && a.nodes[t].main {
                let l = local_set(a, t);
                let f = end_foreign(a, t);
                let k = a.nodes[t].perm == Perm::Active;
                lemma_tapply(a, l, f, k);
                let c = tapply(a, l, f, k)->Some_0;
                lemma_wfd_tapply(a, l, f, k, y);
                lemma_of_unprotect(c.nodes[t]);
                if y == t {
                    lemma_wfd_unprotect(of_node(c.nodes[t]));
                }
            } else if t < a.count {
                lemma_of_unprotect(a.nodes[t]);
                if y == t {
                    lemma_wfd_unprotect(of_node(a.nodes[t]));
                }
            }
        },
        TEv::Expose(p) => {},
        TEv::Retag(p, g) => {
            let rd = g.covers && !new_is_cell(g);
            let c = if rd {
                tree_access(a, p, false)->Ok_0
            } else {
                a
            };
            if rd {
                assert(tree_access(a, p, false) is Ok);
                lemma_xacc_noint(a, p, false, y);
                lemma_access_ti(a, p, false);
            }
            assert(b == tree_new_tag(c, p, g));
            lemma_new_tag_tree(c, p, g);
            assert(b.nodes[y] == c.nodes[y]);
        },
    }
}

/// An access without a pointer created from an integer, in a state whose tags are all in the
/// allocation's tree: a `tapply` of its local and foreign sets.
pub proof fn lemma_xacc_noint(a: AbsState, p: TPtr, wr: bool, y: nat)
    requires
        ti(a),
        all_main(a),
        !(p is Int),
        tree_access(a, p, wr) is Ok,
        y < a.count,
        wfd(of_node(a.nodes[y])),
    ensures
        y < tree_access(a, p, wr)->Ok_0.count,
        wfd(of_node(tree_access(a, p, wr)->Ok_0.nodes[y])),
{
    match p {
        TPtr::Tag(e) => {
            assert(e < a.count);
            lemma_main_sets(a, e, e);
            let x = eff(a, e);
            assert(a.nodes[x].main);
            let l = local_set(a, x);
            let f = foreign_set(a, x);
            assert(tree_access(a, p, wr) == opt_out(tapply(a, l, f, wr)));
            lemma_tapply(a, l, f, wr);
            lemma_wfd_tapply(a, l, f, wr, y);
        },
        _ => {},
    }
}

/// A Frozen or Disabled tag stays so along a run without pointers created from integers.
pub proof fn lemma_fd_run(evs: Seq<TEv>, m1: nat, m2: nat, y: nat)
    requires
        no_int(evs),
        m1 <= m2 <= evs.len(),
        tree_ok(evs.take(m2 as int)),
        y < tree_run(evs.take(m1 as int))->Ok_0.count,
        wfd(of_node(tree_run(evs.take(m1 as int))->Ok_0.nodes[y])),
    ensures
        y < tree_run(evs.take(m2 as int))->Ok_0.count,
        wfd(of_node(tree_run(evs.take(m2 as int))->Ok_0.nodes[y])),
    decreases m2 - m1,
{
    if m2 > m1 {
        let cur = evs.take(m2 as int);
        let pre = evs.take(m2 - 1);
        assert(cur.drop_last() =~= pre);
        assert(cur.last() == evs[m2 - 1]);
        lemma_tree_prefix(cur);
        lemma_fd_run(evs, m1, (m2 - 1) as nat, y);
        lemma_noint_take(evs, m2 - 1);
        lemma_noint_main(pre);
        lemma_ti_run(pre);
        assert(no_int_ev(evs[m2 - 1]));
        lemma_step_wfd(tree_run(pre)->Ok_0, evs[m2 - 1], y);
    }
}

/// The retag at event `c` that creates tag `y` from a shared reference that is not a `Cell`
/// makes it Frozen.
pub proof fn lemma_shared_new(evs: Seq<TEv>, c: nat, y: nat)
    requires
        c < evs.len(),
        tree_ok(evs.take(c as int + 1)),
        tree_run(evs.take(c as int))->Ok_0.count == y,
        y < tree_run(evs.take(c as int + 1))->Ok_0.count,
        evs[c as int] is Retag,
        evs[c as int]->Retag_1.is_shared,
        !new_is_cell(evs[c as int]->Retag_1),
    ensures
        wfd(of_node(tree_run(evs.take(c as int + 1))->Ok_0.nodes[y])),
{
    let cur = evs.take(c as int + 1);
    let pre = evs.take(c as int);
    assert(cur.drop_last() =~= pre);
    assert(cur.last() == evs[c as int]);
    lemma_tree_prefix(cur);
    lemma_ti_run(pre);
    let a = tree_run(pre)->Ok_0;
    let p = evs[c as int]->Retag_0;
    let g = evs[c as int]->Retag_1;
    let rd = g.covers && !new_is_cell(g);
    let cc = if rd {
        tree_access(a, p, false)->Ok_0
    } else {
        a
    };
    if rd {
        assert(tree_access(a, p, false) is Ok);
        lemma_access_tshape(a, p, false);
        lemma_access_ti(a, p, false);
    }
    assert(tree_run(cur)->Ok_0 == tree_new_tag(cc, p, g));
    lemma_new_tag_tree(cc, p, g);
    assert(cc.count == y);
    assert(of_node(tree_new_tag(cc, p, g).nodes[y]) == new_wnode(g));
}

// ---------------------------------------------------------------------------------------------
// Read ends
// ---------------------------------------------------------------------------------------------

/// A protected Reserved that a read gave its conflict.
pub open spec fn wconf(n: WNode) -> WNode {
    WNode { perm: Perm::Reserved { conflicted: true, interior: false }, ..n }
}

/// The end of a protector whose tag is not Active (a read end) changes another tag only by
/// making it conflicted, while it is a protected Reserved (theorem 10 and fact 1).
pub proof fn lemma_read_end_change(a: AbsState, t: nat, y: nat)
    requires
        ti(a),
        fact1(a),
        all_main(a),
        t < a.count,
        end_cond(a.nodes[t]),
        a.nodes[t].perm != Perm::Active,
        y < a.count,
        y != t,
        tapply(a, local_set(a, t), end_foreign(a, t), false) is Some,
        of_node(xend_mid(a, t).nodes[y]) != of_node(a.nodes[y]),
    ensures
        a.nodes[y].protected,
        a.nodes[y].perm == (Perm::Reserved { conflicted: false, interior: false }),
        of_node(xend_mid(a, t).nodes[y]) == wconf(of_node(a.nodes[y])),
        mtag(a, t) && mtag(a, y) && unrel(a, t, y),
{
    reveal(end_foreign);
    let l = local_set(a, t);
    let f = end_foreign(a, t);
    assert(a.nodes[t].main);
    assert(xend_mid(a, t) == tapply(a, l, f, false)->Some_0);
    lemma_xtree_step(a, l, f, false, y);
    let n = of_node(a.nodes[y]);
    reveal(ti);
    assert(node_ok(a.nodes[y]) && node_ok(a.nodes[t]));
    if l.contains(y) {
        // An ancestor of an initialized protected tag is initialized and not Disabled: a local
        // read does not change it.
        assert(a.nodes[t].ancestors.contains(y) && !a.nodes[y].cell);
        assert(anc_ok(of_node(a.nodes[t]), of_node(a.nodes[y])));
        assert(n.initialized && n.perm != Perm::Disabled);
        assert(kstep(n, K::L, false) == Some(n));
    } else if f.contains(y) {
        assert(!a.nodes[t].ancestors.contains(y) && !desc_of(a, t, y) && !a.nodes[y].cell);
        assert(mtag(a, t) && mtag(a, y));
        assert(!a.nodes[y].ancestors.contains(t)) by {
            if a.nodes[y].ancestors.contains(t) {
                assert(desc_of(a, t, y));
            }
        }
        assert(unrel(a, t, y));
        // Fact 1: `y` is not Active.
        assert(n.perm != Perm::Active);
        assert(wn_ok(n));
    } else {
        assert(kstep(n, K::N, false) == Some(n));
    }
}

/// A read end never fails: an ancestor of the initialized protected tag is initialized and not
/// Disabled, and no tag unrelated to it is Active (fact 1).
pub proof fn lemma_read_end_ok(a: AbsState, t: nat)
    requires
        ti(a),
        fact1(a),
        all_main(a),
        t < a.count,
        end_cond(a.nodes[t]),
        a.nodes[t].perm != Perm::Active,
    ensures
        tapply(a, local_set(a, t), end_foreign(a, t), false) is Some,
{
    reveal(end_foreign);
    reveal(ti);
    let l = local_set(a, t);
    let f = end_foreign(a, t);
    lemma_tapply(a, l, f, false);
    assert forall|y: nat| y < a.count implies #[trigger] apply_step(a, l, f, y, false) is Some by {
        lemma_apply_step(a, l, f, y, false);
        let n = of_node(a.nodes[y]);
        assert(node_ok(a.nodes[y]));
        if l.contains(y) {
            if y != t {
                assert(a.nodes[t].ancestors.contains(y) && !a.nodes[y].cell);
                assert(anc_ok(of_node(a.nodes[t]), of_node(a.nodes[y])));
            }
            assert(n.perm != Perm::Disabled);
        } else if f.contains(y) {
            assert(!a.nodes[t].ancestors.contains(y) && !desc_of(a, t, y) && !a.nodes[y].cell);
            assert(mtag(a, t) && mtag(a, y));
            assert(!a.nodes[y].ancestors.contains(t)) by {
                if a.nodes[y].ancestors.contains(t) {
                    assert(desc_of(a, t, y));
                }
            }
            assert(unrel(a, t, y));
            assert(n.perm != Perm::Active);
        }
    }
}


/// `W`'s or `T`'s own reference `t` (slot `i`): what the end lemmas need of it.
pub proof fn lemma_xown_end(a: AbsState, d: XDrv, t: nat, i: int)
    requires
        xrel(a, d),
        t < a.count,
        0 <= i < 2,
        kslot(d.s, i).chosen,
        d.hold[i] == t,
    ensures
        t < d.tags.len(),
        0x40u8 <= d.tags[t as int] < 0x80u8,
        kslot(d.s, i).anc == kbelow(d.tags[t as int]),
        kslot_of(d.s, kbelow(d.tags[t as int])) == kbit(i),
        kbelow(d.tags[t as int]) != 0u8,
        forall|j: int|
            0 <= j < 6 ==> ((kbit(i) & #[trigger] kbit(j)) != 0u8) == (kslot(d.s, j).chosen
                && d.hold[j] == t),
        kend_plan(d.s, d.tags[t as int]).is_w == (i == 0),
        kend_plan(d.s, d.tags[t as int]).is_t == (i == 1),
{
    lemma_xstr_get(a, d);
    assert(xslot_ok(a, d, i));
    let c = d.tags[t as int];
    assert(0x40u8 <= c < 0x80u8) by {
        let an = kslot(d.s, i).anc;
        assert(an < 64 ==> 0x40u8 <= (0x40u8 | an) && (0x40u8 | an) < 0x80u8) by (bit_vector);
    }
    let i2 = lemma_kend_own(a, d, t);
    assert(xinj(d, i, i2));
    assert(i2 == i);
    lemma_kend_plan_own(d.s, c, i);
}

// ---------------------------------------------------------------------------------------------
// A tag that lacks only its conflict
// ---------------------------------------------------------------------------------------------

/// The steps of a conflicted protected Reserved, against the same tag without the conflict: the
/// other takes the same step, and either they agree after it or it still lacks only the
/// conflict.
pub proof fn lemma_wconf_step(n: WNode, k: K, wr: bool)
    requires
        n.perm == (Perm::Reserved { conflicted: false, interior: false }),
        n.protected,
        kstep(wconf(n), k, wr) is Some,
    ensures
        kstep(n, k, wr) is Some,
        kstep(n, k, wr)->Some_0 == kstep(wconf(n), k, wr)->Some_0 || ({
            let m = kstep(n, k, wr)->Some_0;
            &&& m.perm == (Perm::Reserved { conflicted: false, interior: false })
            &&& m.protected
            &&& kstep(wconf(n), k, wr)->Some_0 == wconf(m)
        }),
{
}

pub proof fn lemma_wconf_unprotect(n: WNode)
    requires
        n.perm == (Perm::Reserved { conflicted: false, interior: false }),
    ensures
        w_unprotect(wconf(n)) == w_unprotect(n),
{
}


// =============================================================================================
// The code at protector ends, for a `W` that lacks only its tag's conflict
// =============================================================================================

/// `W` holds its tag exactly, except for the conflict the tag has.
pub open spec fn xconf0(a: AbsState, d: XDrv) -> bool {
    let x = kslot(d.s, 0);
    &&& x.chosen
    &&& x.protected
    &&& slot_perm(x) == (Perm::Reserved { conflicted: false, interior: false })
    &&& of_node(a.nodes[d.hold[0]]) == wconf(slot_node(x))
}

/// The tree's end of `t`'s protector changes another tag as its access does.
pub proof fn lemma_xend_tree_other(a: AbsState, t: nat, y: nat)
    requires
        t < a.count,
        tree_end(a, t) is Ok,
        y < a.count,
        y != t,
    ensures
        y < tree_end(a, t)->Ok_0.count,
        of_node(tree_end(a, t)->Ok_0.nodes[y]) == of_node(xend_mid(a, t).nodes[y]),
{
    let n = a.nodes[t];
    if end_cond(n) && n.main {
        let l = local_set(a, t);
        let f = end_foreign(a, t);
        let wr = n.perm == Perm::Active;
        assert(tapply(a, l, f, wr) is Some);
        lemma_tapply(a, l, f, wr);
        let b = tapply(a, l, f, wr)->Some_0;
        assert(xend_mid(a, t) == b);
        assert(tree_end(a, t) == Out::Ok(set_node(b, t, unprotect(b.nodes[t]))));
    } else if !end_cond(n) {
        assert(xend_mid(a, t) == a);
        assert(tree_end(a, t) == Out::Ok(set_node(a, t, unprotect(n))));
    }
}

/// The plan of the end of a protector that is neither `W`'s nor `T`'s own reference: `W` is not
/// among the slots it ends, and the code does not apply its access.
#[verifier::spinoff_prover]
pub proof fn lemma_kend_plan_other(a: AbsState, d: XDrv, t: nat)
    requires
        xrel(a, d),
        t < a.count,
        kslot(d.s, 0).chosen,
        d.hold[0] != t,
        !(kslot(d.s, 1).chosen && d.hold[1] == t),
    ensures
        ({
            let p = kend_plan(d.s, d.tags[t as int]);
            &&& !p.is_w && !p.is_t
            &&& p.ends & 1u8 == 0u8
        }),
{
    lemma_xstr_get(a, d);
    let s = d.s;
    let c = d.tags[t as int];
    if 0x40u8 <= c && c < 0x80u8 {
        let i = lemma_kend_own(a, d, t);
        assert(i != 0 && i != 1);
        lemma_kend_plan_own(s, c, i);
        assert(kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8 && kbit(5) == 32u8);
        assert(4u8 & 1u8 == 0u8 && 8u8 & 1u8 == 0u8 && 16u8 & 1u8 == 0u8 && 32u8 & 1u8 == 0u8)
            by (bit_vector);
    } else {
        lemma_kend_noown(a, d, t);
        lemma_kend_plan_noown(a, d, t);
        assert(0u8 & 1u8 == 0u8) by (bit_vector);
    }
}

/// The code's end of a protector that is neither `W`'s nor `T`'s own reference leaves `W`'s node
/// as it is (only the skipped-end bookkeeping changes it).
#[verifier::spinoff_prover]
pub proof fn lemma_kend_w_other(s: KState, c: u8)
    requires
        !s.lost,
        !kend_plan(s, c).is_w,
        !kend_plan(s, c).is_t,
        kend_plan(s, c).ends & 1u8 == 0u8,
    ensures
        kend(s, c).1.w.chosen == s.w.chosen,
        slot_node(kend(s, c).1.w) == slot_node(s.w),
        kend(s, c).1.w.protected == s.w.protected,
{
    hide(kend);
    hide(kskip_slot);
    hide(unprotect_fn);
    let p = kend_plan(s, c);
    let s1 = kend_skip(s, c);
    lemma_kend_parts(s, c);
    let acc = kend_acc(s, s1, c);
    assert(!acc.applies);
    assert(!acc.go && acc.local == 0u8 && acc.foreign == 0u8);
    lemma_kapply_zero(s1);
    assert(kend(s, c).1 == kunprotect(s1, p.ends));
    lemma_kunprotect_j(s1, p.ends, 0);
    lemma_kend_skip_j(s, c, 0);
    assert(kbit(0) == 1u8);
    reveal(kskip_slot);
    reveal(unprotect_fn);
}

/// The end of a protector that is neither `W`'s nor `T`'s own reference: the code leaves `W`'s
/// node as it is, and the tree changes `W`'s tag as the end access does.
pub proof fn lemma_xend_w_other(a: AbsState, d: XDrv, pend: u8, t: nat)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        t < a.count,
        tree_end(a, t) is Ok,
        kend(d.s, d.tags[t as int]).0 == WATCHED_OK,
        kslot(d.s, 0).chosen,
        d.hold[0] != t,
        !(kslot(d.s, 1).chosen && d.hold[1] == t),
    ensures
        ({
            let d2 = XDrv { s: kend(d.s, d.tags[t as int]).1, ..d };
            let a2 = tree_end(a, t)->Ok_0;
            &&& kslot(d2.s, 0).chosen
            &&& slot_node(kslot(d2.s, 0)) == slot_node(kslot(d.s, 0))
            &&& kslot(d2.s, 0).protected == kslot(d.s, 0).protected
            &&& d.hold[0] < a2.count
            &&& of_node(a2.nodes[d.hold[0]]) == of_node(xend_mid(a, t).nodes[d.hold[0]])
        }),
{
    lemma_klost(d.s);
    lemma_xstr_get(a, d);
    assert(xslot_ok(a, d, 0));
    lemma_kend_plan_other(a, d, t);
    lemma_kend_w_other(d.s, d.tags[t as int]);
    lemma_xend_tree_other(a, t, d.hold[0]);
}

/// The end of `W`'s or `T`'s own reference (slot `i`), from a `W` that lacks only its tag's
/// conflict: after it `W` still lacks at most that conflict, and after `W`'s own end it is exact.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_xconf_end_wt(a: AbsState, d: XDrv, pend: u8, t: nat, i: int)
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
        kend(d.s, d.tags[t as int]).0 == WATCHED_OK,
        xconf0(a, d),
    ensures
        ({
            let d2 = XDrv { s: kend(d.s, d.tags[t as int]).1, ..d };
            let a2 = tree_end(a, t)->Ok_0;
            &&& kslot(d2.s, 0).chosen
            &&& d.hold[0] < a2.count
            &&& xexact(a2, d2, 0) || xconf0(a2, d2)
            &&& i == 0 ==> xexact(a2, d2, 0)
        }),
{
    hide(kend);
    lemma_klost(d.s);
    let s = d.s;
    let c = d.tags[t as int];
    let n = a.nodes[t];
    let x = kslot(s, i);
    let y = d.hold[0];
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
    assert(xperm_j(a, d, pend, 0));
    assert(xslot_ok(a, d, 0));
    lemma_xsr_end(x, n, x.tree == 0, pend & kbit(i) != 0u8);
    let bit = kbit(i);
    assert(1u8 & 3u8 == 1u8 && 2u8 & 3u8 == 2u8) by (bit_vector);
    assert(p.ends & 3u8 == bit);
    lemma_kwild_slots_j(a, d, i);
    let ws = kwild_slots(s);
    assert((bit & ws != 0u8) == (ws & bit != 0u8)) by (bit_vector);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8);
    let x0 = kslot(s, 0);
    assert(slot_ok(x0));
    let sn = slot_node(x0);
    assert(of_node(a.nodes[y]) == wconf(sn));
    assert((bit & 1u8 != 0u8) == (i == 0)) by {
        assert(1u8 & 1u8 != 0u8 && 2u8 & 1u8 == 0u8) by (bit_vector);
    }
    assert((i == 0) == (y == t)) by {
        if y == t {
            assert((bit & kbit(0)) != 0u8);
        }
    }
    if !end_cond(n) {
        lemma_kapply_zero(s);
        assert(tree_end(a, t) == Out::Ok(set_node(a, t, unprotect(n))));
        assert(kend(s, c).1 == kunprotect(s, p.ends));
        lemma_kunprotect_j(s, p.ends, 0);
        lemma_slot_unprotect(x0);
        lemma_of_unprotect(n);
        if i == 0 {
            assert(p.ends & kbit(0) != 0u8);
            lemma_wconf_unprotect(sn);
        } else {
            assert(p.ends & kbit(0) == 0u8);
        }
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
        lemma_xmasks_end_wt(a, d, t, i, 0);
        assert(xmasks_j(a, d, l, f, lm, fm, 0u8, 0));
        let r = kapply(s, lm, fm, wr);
        assert(r.0 == WATCHED_OK);
        lemma_kapply_j(s, lm, fm, wr, 0);
        let lj = lm & kbit(0) != 0u8;
        let fj = fm & kbit(0) != 0u8;
        assert(r.0 == check_fn(x0, lj, fj, wr));
        let x1 = step_fn(x0, lj, fj, wr);
        assert(kslot(r.1, 0) == x1);
        lemma_slot_step(x0, lj, fj, wr);
        let b = tapply(a, l, f, wr)->Some_0;
        lemma_xtree_step(a, l, f, wr, y);
        assert(kind_of(lj, fj) == kof(l, f, y));
        lemma_wconf_step(sn, kof(l, f, y), wr);
        assert(slot_node(x1) == kstep(sn, kof(l, f, y), wr)->Some_0);
        assert(of_node(b.nodes[y]) == kstep(wconf(sn), kof(l, f, y), wr)->Some_0);
        lemma_tapply(a, l, f, wr);
        assert(tree_end(a, t) == Out::Ok(set_node(b, t, unprotect(b.nodes[t]))));
        assert(kend(s, c).1 == kunprotect(r.1, p.ends));
        lemma_kunprotect_j(r.1, p.ends, 0);
        lemma_slot_unprotect(x1);
        lemma_of_unprotect(b.nodes[t]);
        lemma_kapply_kshape(s, lm, fm, wr);
        lemma_kshape_j(s, r.1, 0);
        if i == 0 {
            assert(p.ends & kbit(0) != 0u8);
            let m = slot_node(x1);
            if m != of_node(b.nodes[y]) {
                lemma_wconf_unprotect(m);
            }
        } else {
            assert(p.ends & kbit(0) == 0u8);
        }
    }
}


// =============================================================================================
// `W` exact at the failing event, with `noexp`'s choice of `T`
// =============================================================================================

/// `W` exact, or lacking only the conflict that the end at some event `i` before `k` gave its
/// protected tag (the end of an older tag: A5 removes it before the next event that is not a
/// protector end).
pub open spec fn xwr(evs: Seq<TEv>, a: AbsState, d: XDrv, k: int) -> bool {
    ||| xexact(a, d, 0)
    ||| xconf0(a, d) && exists|i: int| #[trigger] xpend_from(evs, i, k, d.hold[0])
}

/// One event of a run, from a state where `W` holds `y` exact or lacking only its conflict,
/// when the end, if it changes `y` and is not applied, is a read: the same after it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xwr_step(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    j: int, y: nat, tt: Option<nat>)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        no_int(evs),
        0 <= j < evs.len(),
        tree_ok(evs.take(j + 1)),
        forall|m: int| 0 <= m <= j ==> #[trigger] codes[m] == WATCHED_OK,
        xtargets(ch, Some(y), tt),
        y != 0,
        tt is Some ==> tt->Some_0 != 0 && tt != Some(y),
        xwhold(tr[j], y),
        xwr(evs, tree_run(evs.take(j))->Ok_0, tr[j], j),
        evs[j] is EndProt && evs[j]->EndProt_0 != y && of_node(xend_mid(tree_run(evs.take(
            j))->Ok_0, evs[j]->EndProt_0).nodes[y]) != of_node(tree_run(evs.take(j))->Ok_0.nodes[y])
            ==> xrd(evs, j),
        tr[j].tags[y as int] != WATCHED_UNKNOWN_TAG,
        y < tree_run(evs.take(j))->Ok_0.count,
        !tree_run(evs.take(j))->Ok_0.nodes[y].cell,
    ensures
        xwr(evs, tree_run(evs.take(j + 1))->Ok_0, tr[j + 1], j + 1),
        xwhold(tr[j + 1], y),
        tr[j + 1].tags[y as int] != WATCHED_UNKNOWN_TAG,
        y < tree_run(evs.take(j + 1))->Ok_0.count,
        !tree_run(evs.take(j + 1))->Ok_0.nodes[y].cell,
{
    let cur = evs.take(j + 1);
    let pre = evs.take(j);
    assert(cur.drop_last() =~= pre);
    assert(cur.last() == evs[j]);
    lemma_tree_prefix(cur);
    let a = tree_run(pre)->Ok_0;
    let d = tr[j];
    let ev = evs[j];
    theorem_kstruct(ch, evs, tr, codes, j as nat);
    let pend = theorem_kperm(ch, evs, tr, codes, j as nat);
    theorem_facts(pre);
    theorem_fact3(pre);
    lemma_noint_take(evs, j);
    lemma_noint_main(pre);
    assert(xstep(ch, tr[j], evs[j], codes[j], tr[j + 1]));
    assert(codes[j] == WATCHED_OK);
    let b = tree_run(cur)->Ok_0;
    assert(b == tree_step(a, ev)->Ok_0);
    lemma_xstr_get(a, d);
    assert(xslot_ok(a, d, 0));
    // The bookkeeping that `lemma_xrun_wexact` keeps.
    lemma_xrun_holds(ch, evs, tr, codes, (j + 1) as nat, Some(y), tt);
    lemma_xstep_tags(ch, d, ev, codes[j], tr[j + 1], y as int);
    lemma_count_grows(evs, j, j + 1);
    lemma_step_shape_cell(a, ev, y);
    let an = kslot(d.s, 0).anc;
    assert(an < 64 ==> (0x40u8 | an) != 0xFFu8) by (bit_vector);
    assert(tr[j + 1].tags[y as int] != WATCHED_UNKNOWN_TAG);
    assert(y < b.count);
    assert(!b.nodes[y].cell);
    assert(xwhold(tr[j + 1], y));
    let d2 = tr[j + 1];
    if xexact(a, d, 0) {
        let changes = ev is EndProt && ev->EndProt_0 != y && of_node(xend_mid(a,
            ev->EndProt_0).nodes[y]) != of_node(a.nodes[y]);
        let t_end = ev is EndProt && kslot(d.s, 1).chosen && d.hold[1] == ev->EndProt_0;
        if changes && !t_end {
            let t = ev->EndProt_0;
            assert(xrd(evs, j));
            // The end applies (it changes `y`): `t` is a protected tag of the allocation's tree.
            assert(t < a.count && end_cond(a.nodes[t]) && a.nodes[t].main) by {
                if !(t < a.count && end_cond(a.nodes[t]) && a.nodes[t].main) {
                    assert(xend_mid(a, t) == a);
                }
            }
            assert(tree_end(a, t) is Ok);
            assert(tapply(a, local_set(a, t), end_foreign(a, t), false) is Some);
            lemma_read_end_change(a, t, y);
            assert(t < d.tags.len());
            assert(d2 == XDrv { s: kend(d.s, d.tags[t as int]).1, ..d });
            assert(codes[j] == kend(d.s, d.tags[t as int]).0);
            lemma_xend_w_other(a, d, pend, t);
            assert(b == tree_end(a, t)->Ok_0);
            // Fact 3: the ended tag is older than `y`.
            assert(t < y);
            assert(prot_at(evs, j, y));
            assert(xpend_from(evs, j, j + 1, y));
            assert(xconf0(b, d2));
        } else {
            if ev is EndProt && ev->EndProt_0 == y {
                lemma_xown_end(a, d, y, 0);
                assert(xend_applied(d, y));
            }
            if t_end {
                let t = ev->EndProt_0;
                assert(xslot_ok(a, d, 1));
                lemma_xown_end(a, d, t, 1);
                assert(xend_applied(d, t));
            }
            if !(ev is EndProt) {
                lemma_xpend_zero(evs, tr, j, pend);
            }
            assert(xkeeps(a, d, ev, 0));
            lemma_xexact_step(ch, a, d, pend, ev, codes[j], d2);
            assert(xexact(b, d2, 0));
        }
    } else {
        assert(xconf0(a, d));
        let i0 = choose|i: int| #[trigger] xpend_from(evs, i, j, d.hold[0]);
        assert(d.hold[0] == y);
        assert(xpend_from(evs, i0, j + 1, y));
        if !(ev is EndProt) {
            // A5: `y` is no longer protected.
            lemma_a5_unprotected(evs, i0, j, y);
            assert(false);
        } else {
            let t = ev->EndProt_0;
            if t >= a.count {
                assert(d.tags.len() == a.count);
                assert(d2 == d);
                assert(b == a);
            } else {
                assert(t < d.tags.len());
                assert(d2 == XDrv { s: kend(d.s, d.tags[t as int]).1, ..d });
                assert(codes[j] == kend(d.s, d.tags[t as int]).0);
                assert(b == tree_end(a, t)->Ok_0);
                if t == y {
                    lemma_xown_end(a, d, y, 0);
                    lemma_xconf_end_wt(a, d, pend, y, 0);
                } else if kslot(d.s, 1).chosen && d.hold[1] == t {
                    assert(xslot_ok(a, d, 1));
                    lemma_xown_end(a, d, t, 1);
                    lemma_xconf_end_wt(a, d, pend, t, 1);
                } else {
                    lemma_xend_w_other(a, d, pend, t);
                    // A read end does not change a conflicted tag, and the ends that change
                    // `y` here are reads.
                    if of_node(xend_mid(a, t).nodes[y]) != of_node(a.nodes[y]) {
                        assert(xrd(evs, j));
                        assert(t < a.count && end_cond(a.nodes[t]) && a.nodes[t].main) by {
                            if !(t < a.count && end_cond(a.nodes[t]) && a.nodes[t].main) {
                                assert(xend_mid(a, t) == a);
                            }
                        }
                        assert(tree_end(a, t) is Ok);
                        assert(tapply(a, local_set(a, t), end_foreign(a, t), false) is Some);
                        lemma_read_end_change(a, t, y);
                        assert(false);
                    }
                    assert(xconf0(b, d2));
                }
            }
        }
    }
}

/// From `W`'s start `m0` to `k`: `W` exact or lacking only its conflict, when the ends after the
/// start that change `y` and are not applied are reads.
pub proof fn lemma_xrun_wexact_r(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, k: nat, m0: nat, y: nat, tt: Option<nat>)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        no_int(evs),
        m0 <= k <= evs.len(),
        tree_ok(evs.take(k as int)),
        forall|m: int| 0 <= m < k ==> #[trigger] codes[m] == WATCHED_OK,
        xtargets(ch, Some(y), tt),
        y != 0,
        tt is Some ==> tt->Some_0 != 0 && tt != Some(y),
        xexact(tree_run(evs.take(m0 as int))->Ok_0, tr[m0 as int], 0),
        xwhold(tr[m0 as int], y),
        tr[m0 as int].tags[y as int] != WATCHED_UNKNOWN_TAG,
        y < tree_run(evs.take(m0 as int))->Ok_0.count,
        !tree_run(evs.take(m0 as int))->Ok_0.nodes[y].cell,
        forall|m: int|
            m0 <= m < k && #[trigger] evs[m] is EndProt && evs[m]->EndProt_0 != y && of_node(
                xend_mid(tree_run(evs.take(m))->Ok_0, evs[m]->EndProt_0).nodes[y]) != of_node(
                tree_run(evs.take(m))->Ok_0.nodes[y]) ==> xrd(evs, m),
    ensures
        xwr(evs, tree_run(evs.take(k as int))->Ok_0, tr[k as int], k as int),
        xwhold(tr[k as int], y),
        tr[k as int].tags[y as int] != WATCHED_UNKNOWN_TAG,
        y < tree_run(evs.take(k as int))->Ok_0.count,
        !tree_run(evs.take(k as int))->Ok_0.nodes[y].cell,
    decreases k - m0,
{
    if k > m0 {
        let j = (k - 1) as int;
        lemma_tree_take_ok(evs, j, k as int);
        lemma_xrun_wexact_r(ch, evs, tr, codes, (k - 1) as nat, m0, y, tt);
        assert(j + 1 == k as int);
        lemma_xwr_step(ch, evs, tr, codes, j, y, tt);
    }
}

/// `W` exact at an event that is not a protector end, for `noexp`'s choice of `T`
/// (`xwx_setup_r`), in runs without pointers created from integers.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xwexact_at_r(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, kk: nat, y: nat, tt: Option<nat>, tp: nat)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        no_int(evs),
        kk < evs.len(),
        !(evs[kk as int] is EndProt),
        tree_ok(evs.take(kk as int)),
        forall|m: int| 0 <= m < kk ==> #[trigger] codes[m] == WATCHED_OK,
        xtargets(ch, Some(y), tt),
        y != 0,
        tt is Some ==> tt->Some_0 != 0 && tt != Some(y),
        y < tree_run(evs.take(kk as int))->Ok_0.count,
        !tree_run(evs.take(kk as int))->Ok_0.nodes[y].cell,
        tr[kk as int].tags[y as int] != WATCHED_UNKNOWN_TAG,
        xwx_setup_r(evs, kk, y, tt, tp),
    ensures
        xexact(tree_run(evs.take(kk as int))->Ok_0, tr[kk as int], 0),
        xwhold(tr[kk as int], y),
{
    lemma_xrun_holds(ch, evs, tr, codes, kk, Some(y), tt);
    let c = lemma_creation(evs, kk, y);
    lemma_tree_take_ok(evs, c as int + 1, kk as int);
    theorem_kstruct(ch, evs, tr, codes, (c + 1) as nat);
    lemma_xstr_get(tree_run(evs.take(c as int + 1))->Ok_0, tr[c as int + 1]);
    lemma_xtags_run(ch, evs, tr, codes, (c + 1) as nat, kk, y);
    lemma_cell_run(evs, (c + 1) as nat, kk, y);
    let m0 = if tt is None {
        lemma_xstart_create(ch, evs, tr, codes, c, y, tt);
        assert forall|m: int|
            c + 1 <= m < kk && #[trigger] evs[m] is EndProt && evs[m]->EndProt_0 != y && of_node(
                xend_mid(tree_run(evs.take(m))->Ok_0, evs[m]->EndProt_0).nodes[y]) != of_node(
                tree_run(evs.take(m))->Ok_0.nodes[y]) implies xrd(evs, m) by {
            lemma_tree_take_ok(evs, m, kk as int);
            lemma_count_grows(evs, c as int + 1, m);
            assert(xchg(evs, m, y));
        }
        (c + 1) as nat
    } else {
        let t = tt->Some_0;
        let at = tree_run(evs.take(tp as int))->Ok_0;
        lemma_tree_take_ok(evs, tp as int, kk as int);
        lemma_tree_take_ok(evs, tp as int + 1, kk as int);
        assert(t < at.count && end_cond(at.nodes[t]) && at.nodes[t].main);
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
        assert forall|m: int|
            tp + 1 <= m < kk && #[trigger] evs[m] is EndProt && evs[m]->EndProt_0 != y && of_node(
                xend_mid(tree_run(evs.take(m))->Ok_0, evs[m]->EndProt_0).nodes[y]) != of_node(
                tree_run(evs.take(m))->Ok_0.nodes[y]) implies xrd(evs, m) by {
            lemma_tree_take_ok(evs, m, kk as int);
            lemma_count_grows(evs, tp as int, m);
            assert(xchg(evs, m, y));
        }
        (tp + 1) as nat
    };
    lemma_tree_take_ok(evs, m0 as int, kk as int);
    lemma_xtags_run(ch, evs, tr, codes, (c + 1) as nat, m0, y);
    lemma_count_grows(evs, c as int + 1, m0 as int);
    lemma_cell_run(evs, (c + 1) as nat, m0, y);
    lemma_xrun_wexact_r(ch, evs, tr, codes, kk, m0, y, tt);
    let a = tree_run(evs.take(kk as int))->Ok_0;
    let d = tr[kk as int];
    if !xexact(a, d, 0) {
        assert(xconf0(a, d));
        let i0 = choose|i: int| #[trigger] xpend_from(evs, i, kk as int, d.hold[0]);
        lemma_a5_unprotected(evs, i0, kk as int, y);
        assert(false);
    }
}


// =============================================================================================
// `noexp`'s choice of the targets
// =============================================================================================

/// `T`'s tag is Active at the event `tp` of its end: a write end.
pub open spec fn xtt_write(evs: Seq<TEv>, tt: Option<nat>, tp: nat) -> bool {
    tt is Some ==> tree_run(evs.take(tp as int))->Ok_0.nodes[tt->Some_0].perm == Perm::Active
}

/// `T` at the tag of the last write end before `kk` that changes `y0` (none if no write end
/// does).
pub proof fn lemma_xsel_t_r(evs: Seq<TEv>, kk: nat, y0: nat) -> (r: (Option<nat>, nat))
    requires
        kk <= evs.len(),
        tree_ok(evs.take(kk as int)),
    ensures
        xwx_setup_r(evs, kk, y0, r.0, r.1),
        xtt_prot(evs, kk, r.0, r.1),
        xtt_write(evs, r.0, r.1),
        r.0 is Some ==> r.0->Some_0 != 0 && r.1 < kk,
{
    let pr = |m: int| xchg(evs, m, y0) && !xrd(evs, m);
    let li = lemma_last_index(pr, kk as int);
    if li is Some {
        let ms = li->Some_0;
        let t = evs[ms]->EndProt_0;
        let am = tree_run(evs.take(ms))->Ok_0;
        lemma_tree_take_ok(evs, ms, kk as int);
        assert(pr(ms));
        assert(xchg(evs, ms, y0));
        assert(t < am.count && end_cond(am.nodes[t]) && am.nodes[t].main);
        lemma_root_run(evs.take(ms));
        assert(t != 0);
        assert forall|m: int| ms < m < kk && #[trigger] xchg(evs, m, y0) implies xrd(evs, m) by {
            assert(!pr(m));
        }
        (Some(t), ms as nat)
    } else {
        assert forall|m: int| 0 <= m < kk && #[trigger] xchg(evs, m, y0) implies xrd(evs, m) by {
            assert(!pr(m));
        }
        (None, 0nat)
    }
}

/// The targets for an access `(p, w)` the tree rejects at `kk`, with `noexp`'s choice of `T`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xsel_acc_r(evs: Seq<TEv>, kk: nat, p: TPtr, w: bool) -> (r: (Option<nat>,
    Option<nat>, nat))
    requires
        kk <= evs.len(),
        no_int(evs),
        !(p is Int),
        tree_ok(evs.take(kk as int)),
        !(tree_access(tree_run(evs.take(kk as int))->Ok_0, p, w) is Ok),
    ensures
        xacc_tgt(evs, kk, p, w, r.0, r.1, r.2),
        xtt_prot(evs, kk, r.1, r.2),
        xtt_write(evs, r.1, r.2),
        r.0 is Some ==> r.0->Some_0 != 0,
        r.1 is Some ==> r.1->Some_0 != 0 && r.2 < kk,
        r.0 is Some && r.1 is Some ==> r.0 != r.1,
        xtgt_ok(evs, kk, r.0, r.1),
{
    hide(wild_access);
    let a = tree_run(evs.take(kk as int))->Ok_0;
    lemma_ti_run(evs.take(kk as int));
    lemma_root_run(evs.take(kk as int));
    lemma_noint_take(evs, kk as int);
    lemma_noint_main(evs.take(kk as int));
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
                assert(a.nodes[x].main);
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
                let tsel = lemma_xsel_t_r(evs, kk, y0);
                assert(xwx_ok(evs, kk, y0, tsel.0, tsel.1));
                lemma_xtt_nocell(evs, kk, tsel.0, tsel.1);
                if a.nodes[y0].cell {
                    lemma_apply_cell(a, l, f, y0, w);
                }
                (Some(y0), tsel.0, tsel.1)
            }
        },
        _ => (None, None, 0nat),
    }
}

/// The targets for the failing event `kk`, with `noexp`'s choice of `T`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_xselect_r(evs: Seq<TEv>, kk: nat) -> (r: (Option<nat>, Option<nat>, nat))
    requires
        kk < evs.len(),
        no_int(evs),
        tree_ok(evs.take(kk as int)),
        !(tree_step(tree_run(evs.take(kk as int))->Ok_0, evs[kk as int]) is Ok),
    ensures
        xsel_ok(evs, kk, r.0, r.1, r.2),
        xtt_write(evs, r.1, r.2),
        r.1 is Some ==> r.2 <= kk,
{
    hide(tree_access);
    let a = tree_run(evs.take(kk as int))->Ok_0;
    lemma_ti_run(evs.take(kk as int));
    lemma_root_run(evs.take(kk as int));
    lemma_noint_take(evs, kk as int);
    lemma_noint_main(evs.take(kk as int));
    theorem_facts(evs.take(kk as int));
    assert(no_int_ev(evs[kk as int]));
    match evs[kk as int] {
        TEv::EndProt(t) => {
            assert(t < a.count && end_cond(a.nodes[t]));
            assert(a.nodes[t].main);
            let l = local_set(a, t);
            let f = end_foreign(a, t);
            let wr = a.nodes[t].perm == Perm::Active;
            lemma_tapply(a, l, f, wr);
            assert(!(tapply(a, l, f, wr) is Some));
            // A read end never fails: the failing end is a write.
            assert(wr) by {
                if !wr {
                    lemma_read_end_ok(a, t);
                }
            }
            assert(exists|y0: nat| y0 < a.count && !(#[trigger] apply_step(a, l, f, y0, wr)
                is Some));
            let y0 = choose|y0: nat| y0 < a.count && !(#[trigger] apply_step(a, l, f, y0, wr)
                is Some);
            lemma_root_step_ok(a, l, f, wr);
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
        },
        TEv::Access(p, wr) => lemma_xsel_acc_r(evs, kk, p, wr),
        TEv::Retag(p, g) => {
            assert(g.covers && !new_is_cell(g));
            lemma_xsel_acc_r(evs, kk, p, false)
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
                lemma_xsel_acc_r(evs, kk, p, true)
            }
        },
        TEv::Expose(p) => {
            (None, None, 0nat)
        },
    }
}


// =============================================================================================
// `T` never holds a shared reference
// =============================================================================================

/// `T` is never filled at a retag of a shared reference (the wrapper's rule under `noexp`).
pub open spec fn xnoexp(evs: Seq<TEv>, tr: Seq<XDrv>) -> bool {
    forall|k: int|
        0 <= k < evs.len() && #[trigger] evs[k] is Retag && evs[k]->Retag_1.is_shared ==> (kslot(
            tr[k + 1].s, 1).chosen ==> kslot(tr[k].s, 1).chosen)
}

/// An event of the code that fills `T` is a retag from a known tag, not of a `Cell`, whose
/// choice is `T`'s: it creates `tt`.
pub proof fn lemma_xt_fill(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv, code: u8, d2: XDrv,
    y: Option<nat>, tt: Option<nat>)
    requires
        xstep(ch, d, ev, code, d2),
        xtargets(ch, y, tt),
        no_int_ev(ev),
        !kslot(d.s, 1).chosen,
        kslot(d2.s, 1).chosen,
    ensures
        ev is Retag,
        tt == Some(d.tags.len() as nat),
        !new_is_cell(ev->Retag_1),
        ev->Retag_0 is Tag && ev->Retag_0->Tag_0 < d.tags.len(),
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(knb_state);
    match ev {
        TEv::Access(p, wr) => {
            lemma_kaccess_kshape(d.s, xtag(d, p), wr, true);
            lemma_kshape_j(d.s, d2.s, 1);
        },
        TEv::Dealloc(p) => {
            lemma_kdealloc_kshape(d.s, xtag(d, p), true);
            lemma_kshape_j(d.s, d2.s, 1);
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_kend_kshape(d.s, d.tags[t as int]);
                lemma_kshape_j(d.s, d2.s, 1);
            }
        },
        TEv::Expose(p) => {},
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
                lemma_kshape_j(d.s, s1, 1);
            }
            let d1 = XDrv { s: s1, ..d };
            assert(xtag(d1, p) == tag);
            assert(d2 == xnew(ch(n), d1, p, g, xs2(d1, p, g, ch(n))));
            lemma_xnb_state(d1, p, g, ch(n), 1);
            let pl = xpl(d1, p, g, ch(n));
            reveal(fill_fn);
            assert(kpick(pl, 1));
            assert(pl.pick_t);
            assert(ch(n) == 1u8);
            assert(pl.fresh);
            match p {
                TPtr::Tag(q) => {
                    if q >= d.tags.len() {
                        assert(tag == WATCHED_UNKNOWN_TAG);
                    }
                },
                TPtr::Unknown => {
                    assert(tag == WATCHED_UNKNOWN_TAG);
                },
                TPtr::Int => {},
            }
        },
    }
}

/// In the instance's run, `T` is never filled at a retag of a shared reference, if `T`'s tag is
/// Active at its end `tp` (before or at the failing event `kk`).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xnoexp_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, kk: nat, e: Seq<TEv>,
    tr: Seq<XDrv>, codes: Seq<u8>, y: Option<nat>, tt: Option<nat>, tp: nat)
    requires
        no_int(evs),
        kk < evs.len(),
        tree_ok(evs.take(kk as int)),
        e.len() <= kk + 1,
        e == evs.take(e.len() as int),
        xtrace(ch, e, tr, codes),
        forall|q: int| 0 <= q < e.len() - 1 ==> #[trigger] codes[q] == WATCHED_OK,
        xtargets(ch, y, tt),
        y is Some ==> y->Some_0 != 0,
        tt is Some ==> tt->Some_0 != 0,
        xtt_prot(evs, kk, tt, tp),
        xtt_write(evs, tt, tp),
    ensures
        xnoexp(e, tr),
{
    assert forall|k: int|
        0 <= k < e.len() && #[trigger] e[k] is Retag && e[k]->Retag_1.is_shared implies (kslot(
        tr[k + 1].s, 1).chosen ==> kslot(tr[k].s, 1).chosen) by {
        if kslot(tr[k + 1].s, 1).chosen && !kslot(tr[k].s, 1).chosen {
            assert(e[k] == evs[k]);
            assert(no_int_ev(evs[k]));
            assert(xstep(ch, tr[k], e[k], codes[k], tr[k + 1]));
            lemma_xt_fill(ch, tr[k], e[k], codes[k], tr[k + 1], y, tt);
            let n = tr[k].tags.len() as nat;
            let t = tt->Some_0;
            assert(t == n);
            // The run's state at `k` is the tree's: `n` is the tree's count there.
            assert(e.take(k) =~= evs.take(k));
            lemma_tree_take_ok(evs, k, kk as int);
            assert(forall|q: int| 0 <= q < k ==> #[trigger] codes[q] == WATCHED_OK);
            theorem_kstruct(ch, e, tr, codes, k as nat);
            lemma_xstr_get(tree_run(evs.take(k))->Ok_0, tr[k]);
            assert(n == tree_run(evs.take(k))->Ok_0.count);
            // `t` exists at `tp`, so `tp` comes after `k`.
            assert(k < tp) by {
                if tp <= k {
                    lemma_count_grows(evs, tp as int, k);
                }
            }
            lemma_tree_take_ok(evs, k + 1, kk as int);
            // The retag at `k` creates `t`, Frozen: a shared reference that is not a `Cell`.
            let cur = evs.take(k + 1);
            assert(cur.drop_last() =~= evs.take(k));
            assert(cur.last() == evs[k]);
            lemma_tree_prefix(cur);
            lemma_ti_run(evs.take(k));
            let a = tree_run(evs.take(k))->Ok_0;
            let p = evs[k]->Retag_0;
            let g = evs[k]->Retag_1;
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
            }
            assert(tree_run(cur)->Ok_0 == tree_new_tag(c, p, g));
            assert(c.count == n);
            assert(tree_run(cur)->Ok_0.count == n + 1);
            lemma_shared_new(evs, k as nat, n);
            lemma_tree_take_ok(evs, tp as int, kk as int);
            lemma_fd_run(evs, (k + 1) as nat, tp, n);
            assert(false);
        }
    }
}


// =============================================================================================
// Theorem 20
// =============================================================================================

/// An instance whose `T` is never filled at a retag of a shared reference reports at event `m`.
pub open spec fn xreport_noexp(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv) -> bool {
    &&& xreport(ch, evs, tr, codes, m, d0)
    &&& xnoexp(evs.take(m as int + 1), tr)
}

/// Theorem 20 (`noexp`'s remainder). Take a run of events without pointers created from
/// integers, that follows Kani's frames (A5), which the tree accepts up to its last event and
/// rejects at its last event. Then for any start of the code, without exposure slots (`k = 0`,
/// as `noexp` initializes it) or with them, some choice of the slots in which `T` is never filled
/// at a retag of a shared reference gives a run of the code that exists, reports `OK` before
/// some event at or before the last, and reports undefined behavior or a fail-closed code at it.
pub proof fn theorem_kcomplete_noexp(evs: Seq<TEv>, d0: XDrv)
    requires
        xinit(d0),
        no_int(evs),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
    ensures
        exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
            #[trigger] xreport_noexp(ch, evs, tr, codes, m, d0),
{
    let kk = (evs.len() - 1) as nat;
    assert(evs.drop_last() =~= evs.take(kk as int));
    assert(evs.take(kk as int + 1) =~= evs);
    let a = tree_run(evs.take(kk as int))->Ok_0;
    let ev = evs[kk as int];
    assert(evs.last() == ev);
    assert(tree_run(evs) == tree_step(a, ev));
    assert(!(tree_step(a, ev) is Ok));
    let sel = lemma_xselect_r(evs, kk);
    let y = sel.0;
    let tt = sel.1;
    let tp = sel.2;
    let r = lemma_xbuild(evs, kk, d0, y, tt, tp, kk);
    let sl = xsl(evs, kk, d0.s.exposed_values, y, tt, d0.s.expose_slots);
    let ch = xch(y, tt, sl);
    lemma_xsl_props(evs, kk, d0.s.exposed_values, y, tt, d0.s.expose_slots);
    lemma_xch_targets(y, tt, sl);
    let (fail, m, tr, codes) = r;
    if fail {
        assert(xreport(ch, evs, tr, codes, m, d0));
        lemma_xnoexp_run(ch, evs, kk, evs.take(m as int + 1), tr, codes, y, tt, tp);
        assert(xreport_noexp(ch, evs, tr, codes, m, d0));
    } else {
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
        lemma_xfinal(ch, evs, tr2, codes2, kk, y, tt, tp);
        assert(xreport(ch, evs, tr2, codes2, kk, d0));
        lemma_xnoexp_run(ch, evs, kk, evs, tr2, codes2, y, tt, tp);
        assert(xreport_noexp(ch, evs, tr2, codes2, kk, d0));
    }
}

} // verus!
