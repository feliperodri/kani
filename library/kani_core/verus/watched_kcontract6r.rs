// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Loop contracts with exposure slots (`k >= 1`) along runs, without pointers created from
//! integers. For the iteration the argument needs, the virtual run (`watched_kvirt.rs`) keeps
//! the exposures the contract run of that iteration can see; theorem 19's run on it is the
//! instance whose exposure slots hold the first `k` tags exposed before the loop and in the
//! iteration, and its `W` and `T` behave as those of the `k = 0` instance on the run
//! (`watched_kwt.rs`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, cand_fn, unprotect_fn, slot_empty_fn, WATCHED_OK,
    WATCHED_EXPOSED_TAG, WATCHED_UNKNOWN_TAG, WATCHED_OTHER_TAG, WATCHED_UNKNOWN,
};
use crate::watched_compose::{slot_perm, slot_node, slot_ok, no_int, no_int_ev, lemma_slot_none};
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kloop::*;
use crate::watched_kwild::*;
use crate::watched_kperm::*;
use crate::watched_kalarm::*;
use crate::watched_kcomplete::*;
use crate::watched_kinst::*;
use crate::watched_knoexp::*;
use crate::watched_kloopr::*;
use crate::watched_kcontract::*;
use crate::watched_kcontractr::*;
use crate::watched_kcontract6::*;
use crate::watched_kvirt::*;
use crate::watched_kwt::*;
use crate::watched_kcompose::{lemma_kend_parts, lemma_m6_bit6, kpick};

verus! {

// =============================================================================================
// The virtual run keeps the hypotheses
// =============================================================================================

/// The protector ends and protections of the virtual run are the run's.
pub proof fn lemma_cvirt_prot(evs: Seq<TEv>, keep: spec_fn(int) -> bool, n: nat, i: int, x: nat)
    requires
        no_int(evs),
        n > evs.len(),
        0 <= i <= evs.len(),
    ensures
        prot_at(cvirt(evs, keep, n), i, x) == prot_at(evs, i, x),
        tree_ok(evs.take(i)) ==> tree_run(cvirt(evs, keep, n).take(i))->Ok_0.count == tree_run(
            evs.take(i))->Ok_0.count,
{
    lemma_tsim_run(evs, keep, n, i);
    let v = cvirt(evs, keep, n);
    if tree_ok(evs.take(i)) {
        let a = tree_run(v.take(i))->Ok_0;
        let b = tree_run(evs.take(i))->Ok_0;
        if x < a.count {
            assert(nsim(a.nodes[x], b.nodes[x]));
        }
    }
}

/// Kani's frames (A5) hold on the virtual run.
pub proof fn lemma_cvirt_a5(evs: Seq<TEv>, keep: spec_fn(int) -> bool, n: nat)
    requires
        a5_frames(evs),
        no_int(evs),
        n > evs.len(),
    ensures
        a5_frames(cvirt(evs, keep, n)),
{
    let v = cvirt(evs, keep, n);
    assert forall|i: int, x: nat, m: int|
        #![trigger prot_at(v, i, x), v[m]]
        0 <= i < m < v.len() && v[i] is EndProt && !(v[m] is EndProt) && v[i]->EndProt_0 < x
            && prot_at(v, i, x) implies exists|j: int| i < j < m && #[trigger] v[j]
        == TEv::EndProt(x) by {
        lemma_cvirt_prot(evs, keep, n, i, x);
        assert(prot_at(evs, i, x));
        assert(v[m] == evs[m]);
        if !(evs[i] is EndProt) {
            assert(v[i] == TEv::EndProt(n));
            lemma_count_bound(evs.take(i));
            assert(false);
        }
        assert(v[i] == evs[i]);
        assert(evs[m] == v[m]);
        let j = choose|j: int| i < j < m && #[trigger] evs[j] == TEv::EndProt(x);
        assert(v[j] == evs[j]);
    }
}

/// L2 holds on the virtual run.
pub proof fn lemma_cvirt_cl2(evs: Seq<TEv>, keep: spec_fn(int) -> bool, n: nat, b: nat, l: nat)
    requires
        cl2(evs, b, l),
        no_int(evs),
        n > evs.len(),
        b <= l <= evs.len(),
        tree_ok(evs.take(b as int)),
    ensures
        cl2(cvirt(evs, keep, n), b, l),
{
    let v = cvirt(evs, keep, n);
    lemma_cvirt_prot(evs, keep, n, b as int, 0);
    lemma_count_bound(evs.take(b as int));
    assert forall|m: int| b <= m < l && #[trigger] v[m] is EndProt implies v[m]->EndProt_0
        >= tree_run(v.take(b as int))->Ok_0.count by {
        if v[m] != evs[m] {
            assert(v[m] == TEv::EndProt(n));
        } else {
            assert(evs[m] is EndProt);
        }
    }
}

/// L4 holds on the virtual run.
pub proof fn lemma_cvirt_cl4(evs: Seq<TEv>, keep: spec_fn(int) -> bool, n: nat, b: nat, l: nat)
    requires
        cl4(evs, b, l),
        no_int(evs),
        n > evs.len(),
        b <= l <= evs.len(),
        tree_ok(evs.take(l as int)),
    ensures
        cl4(cvirt(evs, keep, n), b, l),
{
    let v = cvirt(evs, keep, n);
    lemma_tree_take_ok(evs, b as int, l as int);
    lemma_cvirt_prot(evs, keep, n, b as int, 0);
    lemma_cvirt_prot(evs, keep, n, l as int, 0);
    lemma_tsim_run(evs, keep, n, l as int);
    let a = tree_run(v.take(l as int))->Ok_0;
    let a0 = tree_run(evs.take(l as int))->Ok_0;
    assert forall|q: nat|
        tree_run(v.take(b as int))->Ok_0.count <= q < a.count implies !(#[trigger] a.nodes[q]).protected by {
        assert(nsim(a.nodes[q], a0.nodes[q]));
        assert(!a0.nodes[q].protected);
    }
}

/// The protection of `T`'s target holds on the virtual run.
pub proof fn lemma_cvirt_xtt(evs: Seq<TEv>, keep: spec_fn(int) -> bool, n: nat, kk: nat,
    tt: Option<nat>, tp: nat)
    requires
        xtt_prot(evs, kk, tt, tp),
        no_int(evs),
        n > evs.len(),
        kk <= evs.len(),
        tree_ok(evs.take(kk as int)),
    ensures
        xtt_prot(cvirt(evs, keep, n), kk, tt, tp),
{
    if tt is Some {
        lemma_tree_take_ok(evs, tp as int, kk as int);
        lemma_cvirt_prot(evs, keep, n, tp as int, tt->Some_0);
        lemma_tsim_run(evs, keep, n, tp as int);
        let a = tree_run(cvirt(evs, keep, n).take(tp as int))->Ok_0;
        let a0 = tree_run(evs.take(tp as int))->Ok_0;
        assert(nsim(a.nodes[tt->Some_0], a0.nodes[tt->Some_0]));
    }
}

/// `W`'s and `T`'s targets are not `Cell`s on a virtual run either.
pub proof fn lemma_cvirt_xtgt(evs: Seq<TEv>, keep: spec_fn(int) -> bool, n: nat, kk: nat,
    y: Option<nat>, tt: Option<nat>)
    requires
        xtgt_ok(evs, kk, y, tt),
        no_int(evs),
        n > evs.len(),
        kk <= evs.len(),
        tree_ok(evs.take(kk as int)),
    ensures
        xtgt_ok(cvirt(evs, keep, n), kk, y, tt),
{
    lemma_tsim_run(evs, keep, n, kk as int);
    let a = tree_run(cvirt(evs, keep, n).take(kk as int))->Ok_0;
    let a0 = tree_run(evs.take(kk as int))->Ok_0;
    if y is Some && y->Some_0 < a.count {
        assert(nsim(a.nodes[y->Some_0], a0.nodes[y->Some_0]));
    }
    if tt is Some && tt->Some_0 < a.count {
        assert(nsim(a.nodes[tt->Some_0], a0.nodes[tt->Some_0]));
    }
}

/// The choices of two instances with the same targets agree on `W` and `T`.
pub proof fn lemma_cwt_ch_xch(y: Option<nat>, tt: Option<nat>, sl0: Seq<nat>, sl1: Seq<nat>)
    requires
        y is Some && tt is Some ==> y != tt,
        sl0.len() <= 4,
        sl1.len() <= 4,
    ensures
        cwt_ch(xch(y, tt, sl0), xch(y, tt, sl1)),
{
    lemma_xch_targets(y, tt, sl0);
    lemma_xch_targets(y, tt, sl1);
    let c0 = xch(y, tt, sl0);
    let c1 = xch(y, tt, sl1);
    assert forall|n: nat| ((#[trigger] c0(n)) == 0u8) == (c1(n) == 0u8) && (c0(n) == 1u8) == (c1(n)
        == 1u8) by {
        if c0(n) == 0u8 {
            assert(y == Some(n));
        }
        if c1(n) == 0u8 {
            assert(y == Some(n));
        }
        if c0(n) == 1u8 {
            assert(tt == Some(n));
        }
        if c1(n) == 1u8 {
            assert(tt == Some(n));
        }
    }
}

// =============================================================================================
// The tags a contract run knows
// =============================================================================================

/// The tags the contract run of the segment from `l` knows before event `t`: the tags older
/// than the loop (`nb` of them), and those the segment creates, at a retag of a tag it knows
/// whose pointer it did not reset.
pub open spec fn cknown(evs: Seq<TEv>, nb: nat, l: int, rs: Seq<bool>, t: int, q: nat) -> bool
    decreases t - l,
{
    if t <= l {
        q < nb
    } else {
        let u = t - 1;
        cknown(evs, nb, l, rs, u, q) || (evs[u] is Retag && evs[u]->Retag_0 is Tag && q
            == tree_run(evs.take(u))->Ok_0.count && evs[u]->Retag_0->Tag_0 < q && cknown(evs, nb,
            l, rs, u, evs[u]->Retag_0->Tag_0) && !rs[u - l])
    }
}

/// Knowing is kept.
pub proof fn lemma_cknown_mono(evs: Seq<TEv>, nb: nat, l: int, rs: Seq<bool>, t1: int, t2: int,
    q: nat)
    requires
        t1 <= t2,
        cknown(evs, nb, l, rs, t1, q),
    ensures
        cknown(evs, nb, l, rs, t2, q),
    decreases t2 - t1,
{
    if t1 < t2 {
        lemma_cknown_mono(evs, nb, l, rs, t1, t2 - 1, q);
        if t2 - 1 < l {
            assert(cknown(evs, nb, l, rs, t2 - 1, q));
        }
    }
}

/// A tag the contract run knows is older than the loop, or created in the segment.
pub proof fn lemma_cknown_range(evs: Seq<TEv>, nb: nat, l: int, rs: Seq<bool>, t: int, q: nat)
    requires
        0 <= l <= t <= evs.len(),
        tree_ok(evs.take(t)),
        cknown(evs, nb, l, rs, t, q),
        nb <= tree_run(evs.take(l))->Ok_0.count,
    ensures
        q < nb || (tree_run(evs.take(l))->Ok_0.count <= q < tree_run(evs.take(t))->Ok_0.count),
        q < tree_run(evs.take(t))->Ok_0.count,
    decreases t - l,
{
    if t > l {
        let u = t - 1;
        let cur = evs.take(t);
        assert(cur.drop_last() =~= evs.take(u));
        lemma_tree_prefix(cur);
        lemma_count_grows(evs, l, u);
        lemma_count_grows(evs, u, t);
        if cknown(evs, nb, l, rs, u, q) {
            lemma_cknown_range(evs, nb, l, rs, u, q);
        } else {
            assert(cur.last() == evs[u]);
            lemma_ti_run(evs.take(u));
            let a = tree_run(evs.take(u))->Ok_0;
            assert(q == a.count);
            let p = evs[u]->Retag_0;
            let g = evs[u]->Retag_1;
            lemma_count_step(a, evs[u]);
            // The retag adds the tag `q`.
            let rd = g.covers && !new_is_cell(g);
            let c = if rd {
                tree_access(a, p, false)->Ok_0
            } else {
                a
            };
            if rd {
                lemma_access_tshape(a, p, false);
                lemma_access_ti(a, p, false);
            }
            lemma_new_tag_tree(c, p, g);
            assert(tree_run(cur)->Ok_0 == tree_new_tag(c, p, g));
        }
    }
}

/// The tags the contract run knows are closed under ancestors.
pub proof fn lemma_cknown_anc(evs: Seq<TEv>, nb: nat, l: int, rs: Seq<bool>, t: int, q: nat,
    u: nat)
    requires
        0 <= l <= t <= evs.len(),
        tree_ok(evs.take(t)),
        nb <= tree_run(evs.take(l))->Ok_0.count,
        cknown(evs, nb, l, rs, t, q),
        tree_run(evs.take(t))->Ok_0.nodes[q].ancestors.contains(u),
    ensures
        cknown(evs, nb, l, rs, t, u),
    decreases t - l,
{
    lemma_ti_run(evs.take(t));
    lemma_cknown_range(evs, nb, l, rs, t, q);
    if t == l {
        reveal(ti);
    } else {
        let w = t - 1;
        let cur = evs.take(t);
        assert(cur.drop_last() =~= evs.take(w));
        assert(cur.last() == evs[w]);
        lemma_tree_prefix(cur);
        let a = tree_run(evs.take(w))->Ok_0;
        lemma_ti_run(evs.take(w));
        let ev = evs[w];
        if ev is Retag {
            let p = ev->Retag_0;
            let g = ev->Retag_1;
            let rd = g.covers && !new_is_cell(g);
            let c = if rd {
                tree_access(a, p, false)->Ok_0
            } else {
                a
            };
            if rd {
                lemma_access_tshape(a, p, false);
                lemma_access_ti(a, p, false);
            }
            lemma_new_tag_tree(c, p, g);
            assert(tree_run(cur)->Ok_0 == tree_new_tag(c, p, g));
            if cknown(evs, nb, l, rs, w, q) {
                lemma_cknown_range(evs, nb, l, rs, w, q);
                assert(same_shape(c.nodes[q], a.nodes[q])) by {
                    if rd {
                        assert(tshape(a, c));
                    }
                }
                lemma_cknown_anc(evs, nb, l, rs, w, q, u);
                lemma_cknown_mono(evs, nb, l, rs, w, t, u);
            } else {
                let pq = p->Tag_0;
                assert(q == a.count && pq < q);
                assert(tree_run(cur)->Ok_0.nodes[q] == new_node(c, Some(pq), c.count, g));
                if u != q {
                    assert(c.nodes[pq].ancestors.contains(u));
                    assert(same_shape(c.nodes[pq], a.nodes[pq])) by {
                        if rd {
                            assert(tshape(a, c));
                        }
                    }
                    lemma_cknown_anc(evs, nb, l, rs, w, pq, u);
                    lemma_cknown_mono(evs, nb, l, rs, w, t, u);
                }
            }
        } else {
            assert(cknown(evs, nb, l, rs, w, q));
            lemma_cknown_range(evs, nb, l, rs, w, q);
            lemma_step_anc(a, ev);
            lemma_cknown_anc(evs, nb, l, rs, w, q, u);
            lemma_cknown_mono(evs, nb, l, rs, w, t, u);
        }
    }
}

/// Whether the contract run knows a tag the segment creates is decided at its creation.
pub proof fn lemma_cknown_created(evs: Seq<TEv>, nb: nat, l: int, rs: Seq<bool>, u: int, t: int)
    requires
        0 <= l <= u < t <= evs.len(),
        tree_ok(evs.take(t)),
        nb <= tree_run(evs.take(l))->Ok_0.count,
        tree_run(evs.take(u + 1))->Ok_0.count == tree_run(evs.take(u))->Ok_0.count + 1,
    ensures
        ({
            let q = tree_run(evs.take(u))->Ok_0.count;
            &&& !cknown(evs, nb, l, rs, u, q)
            &&& cknown(evs, nb, l, rs, t, q) == cknown(evs, nb, l, rs, u + 1, q)
        }),
    decreases t - u,
{
    let q = tree_run(evs.take(u))->Ok_0.count;
    lemma_tree_take_ok(evs, u, t);
    lemma_tree_take_ok(evs, u + 1, t);
    if cknown(evs, nb, l, rs, u, q) {
        lemma_cknown_range(evs, nb, l, rs, u, q);
    }
    if t > u + 1 {
        lemma_tree_take_ok(evs, t - 1, t);
        lemma_cknown_created(evs, nb, l, rs, u, t - 1);
        lemma_count_grows(evs, u + 1, t - 1);
    }
}

// =============================================================================================
// Holds and choices with exposure slots
// =============================================================================================

/// The holds of the unrolled run from `b` to `k`: a slot filled at `b` keeps its tag; a slot
/// filled since holds a tag created since.
pub proof fn lemma_xhold_run6(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, b: nat, k: nat, j: int)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        b <= k <= evs.len(),
        tree_ok(evs.take(k as int)),
        0 <= j < 6,
    ensures
        tr[b as int].tags.len() <= tr[k as int].tags.len(),
        kslot(tr[b as int].s, j).chosen ==> kslot(tr[k as int].s, j).chosen && tr[k as int].hold[j]
            == tr[b as int].hold[j],
        kslot(tr[k as int].s, j).chosen && !kslot(tr[b as int].s, j).chosen
            ==> tr[b as int].tags.len() <= tr[k as int].hold[j],
    decreases k - b,
{
    if k > b {
        let m = (k - 1) as nat;
        let cur = evs.take(k as int);
        assert(cur.drop_last() =~= evs.take(m as int));
        lemma_tree_prefix(cur);
        lemma_xhold_run6(ch, evs, tr, codes, b, m, j);
        lemma_cctx_run(ch, evs, tr, codes, m);
        lemma_nolost_run(ch, evs, tr, codes, m);
        assert(xstep(ch, tr[m as int], evs[m as int], codes[m as int], tr[m + 1 as int]));
        assert(no_int_ev(evs[m as int]));
        crate::watched_kcontractr::lemma_xhold_step(ch, tree_run(evs.take(m as int))->Ok_0, tr[m as int], evs[m as int],
            codes[m as int], tr[k as int], j);
    }
}

/// The retag at `m` of the unrolled run: the contract run's choice `cchk(ch, tr[k])` is
/// `cchoice`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cagree_at6(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, k: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        m < k <= evs.len(),
        tree_ok(evs.take(k as int)),
        evs[m as int] is Retag,
        xadds(tr[m as int], evs[m as int]->Retag_0, evs[m as int]->Retag_1),
    ensures
        ({
            let d = tr[m as int];
            let p = evs[m as int]->Retag_0;
            let g = evs[m as int]->Retag_1;
            let n = d.tags.len() as nat;
            cchk(ch, tr[k as int])(n) == cchoice(cread(d.s, xtag(d, p), g).1, xtag(d, p), g, ch(n))
        }),
{
    hide(knb_plan);
    hide(cread);
    let d = tr[m as int];
    let p = evs[m as int]->Retag_0;
    let g = evs[m as int]->Retag_1;
    let n = d.tags.len() as nat;
    let pl = cplan_of(ch, d, p, g);
    assert(pl.picked == m6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4))
        by {
        reveal(knb_plan);
    }
    lemma_cpicked(pl);
    let cur = evs.take(k as int);
    lemma_tree_take_ok(evs, m as int, k as int);
    lemma_tree_take_ok(evs, (m + 1) as int, k as int);
    lemma_cctx_run(ch, evs, tr, codes, m);
    lemma_nolost_run(ch, evs, tr, codes, m);
    lemma_cctx_get(tree_run(evs.take(m as int))->Ok_0, d);
    assert(xstep(ch, d, evs[m as int], codes[m as int], tr[m + 1 as int]));
    assert(evs[m as int] == TEv::Retag(p, g));
    assert(no_int_ev(evs[m as int]));
    lemma_xtag_known(tree_run(evs.take(m as int))->Ok_0, d, p);
    let dn = tr[k as int];
    if pl.picked != 0u8 {
        let j = choose|j: int| 0 <= j < 6 && #[trigger] kpick(pl, j);
        lemma_xhold_retag(ch, d, p, g, codes[m as int], tr[m + 1 as int], j);
        lemma_xhold_run6(ch, evs, tr, codes, m + 1, k, j);
        assert(xheld(dn, j, n));
        assert(xany(dn, n));
    } else {
        assert forall|j: int| 0 <= j < 6 implies !xheld(dn, j, n) by {
            lemma_xhold_retag(ch, d, p, g, codes[m as int], tr[m + 1 as int], j);
            lemma_xhold_run6(ch, evs, tr, codes, m, k, j);
            lemma_xhold_run6(ch, evs, tr, codes, m + 1, k, j);
            assert(!kpick(pl, j));
            if kslot(d.s, j).chosen {
                assert(d.hold[j] < n);
            }
        }
        assert(!xany(dn, n));
    }
}

/// `cagree` for `cchk(ch, tr[k])` on `l..k`.
pub proof fn lemma_cagree6(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    l: nat, k: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        l <= k <= evs.len(),
        tree_ok(evs.take(k as int)),
    ensures
        cagree(ch, cchk(ch, tr[k as int]), evs, tr, l as int, k as int),
{
    assert forall|m: int|
        l <= m < k && #[trigger] evs[m] is Retag && xadds(tr[m], evs[m]->Retag_0, evs[m]->Retag_1)
        implies cchk(ch, tr[k as int])(tr[m].tags.len() as nat) == cchoice(cread(tr[m].s, xtag(
        tr[m], evs[m]->Retag_0), evs[m]->Retag_1).1, xtag(tr[m], evs[m]->Retag_0), evs[m]->Retag_1,
        ch(tr[m].tags.len() as nat)) by {
        lemma_cagree_at6(ch, evs, tr, codes, m as nat, k);
    }
}

// =============================================================================================
// The virtual run of a segment
// =============================================================================================

/// An exposure the contract run of the segment from `l` sees: through a pointer it did not
/// reset, of a tag it knows.
pub open spec fn cvisible(evs: Seq<TEv>, nb: nat, l: int, rs: Seq<bool>, t: int) -> bool {
    &&& evs[t] is Expose
    &&& evs[t]->Expose_0 is Tag
    &&& evs[t]->Expose_0->Tag_0 < tree_run(evs.take(t))->Ok_0.count
    &&& cknown(evs, nb, l, rs, t, evs[t]->Expose_0->Tag_0)
    &&& !rs[t - l]
}

/// The exposures the virtual run of the segment `l..e` keeps: those before the loop (`b`), and
/// those its contract run sees.
pub open spec fn ckeep(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>) -> spec_fn(
    int,
) -> bool {
    |t: int| t < b || (l <= t < e && cvisible(evs, nb, l, rs, t))
}

pub open spec fn cvs(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>) -> Seq<TEv> {
    cvirt(evs, ckeep(evs, b, nb, l, e, rs), (evs.len() + 1) as nat)
}

/// A tag the contract run of the segment can have in an exposure slot: older than the loop, or
/// known to it.
pub open spec fn clive_e(evs: Seq<TEv>, nb: nat, l: int, e: int, rs: Seq<bool>, x: nat) -> bool {
    x < nb || cknown(evs, nb, l, rs, e, x)
}

/// Every tag the virtual run exposes is one the contract run can have in an exposure slot.
pub proof fn lemma_xexp_live(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>,
    el: spec_fn(nat) -> bool, m: nat)
    requires
        no_int(evs),
        0 <= b <= l <= e <= evs.len(),
        m <= evs.len(),
        tree_ok(evs.take(m as int)),
        nb == tree_run(evs.take(b))->Ok_0.count,
        tree_ok(evs.take(e)),
    ensures
        forall|i: int|
            0 <= i < xexp_list(cvs(evs, b, nb, l, e, rs), m, el).len() ==> #[trigger] clive_e(evs,
                nb, l, e, rs, xexp_list(cvs(evs, b, nb, l, e, rs), m, el)[i]),
    decreases m,
{
    let v = cvs(evs, b, nb, l, e, rs);
    let n = (evs.len() + 1) as nat;
    if m > 0 {
        let u = (m - 1) as nat;
        lemma_tree_take_ok(evs, u as int, m as int);
        lemma_xexp_live(evs, b, nb, l, e, rs, el, u);
        let lu = xexp_list(v, u, el);
        let lm = xexp_list(v, m, el);
        lemma_tsim_run(evs, ckeep(evs, b, nb, l, e, rs), n, u as int);
        let av = tree_run(v.take(u as int))->Ok_0;
        let a = tree_run(evs.take(u as int))->Ok_0;
        match v[u as int] {
            TEv::Expose(TPtr::Tag(e0)) => {
                if e0 < av.count && el(e0) && !lu.contains(e0) {
                    let x = e0;
                    assert(lm == lu.push(x));
                    assert(v[u as int] == evs[u as int]);
                    assert(ckeep(evs, b, nb, l, e, rs)(u as int));
                    assert(av.count == a.count);
                    lemma_tree_take_ok(evs, b, e);
                    lemma_tree_take_ok(evs, l, e);
                    if (u as int) < b {
                        lemma_count_grows(evs, u as int, b);
                    } else {
                        assert(cvisible(evs, nb, l, rs, u as int));
                        lemma_cknown_mono(evs, nb, l, rs, u as int, e, x);
                    }
                    assert forall|i: int| 0 <= i < lm.len() implies #[trigger] clive_e(evs, nb, l, e,
                        rs, lm[i]) by {
                        if i < lu.len() {
                            assert(lm[i] == lu[i]);
                        }
                    }
                } else {
                    assert(lm == lu);
                }
            },
            _ => {
                assert(lm == lu);
            },
        }
    }
}

/// An instance fills an exposure slot only with a tag of its list.
pub proof fn lemma_xch_e(y: Option<nat>, tt: Option<nat>, sl: Seq<nat>, n: nat)
    requires
        2 <= xch(y, tt, sl)(n) < 6,
    ensures
        sl.contains(n),
{
}

/// A step of a run whose event is no exposure and whose retag fills no exposure slot keeps the
/// exposure slots' filling, ancestors, exposure and tags.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_estill_step(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, ev: TEv, code: u8,
    d2: XDrv, j: int)
    requires
        cctx(a, d),
        !d.s.lost,
        no_int_ev(ev),
        !(ev is Expose),
        xstep(ch, d, ev, code, d2),
        2 <= j < 6,
        ev is Retag && xadds(d, ev->Retag_0, ev->Retag_1) ==> !(2 <= ch(d.tags.len() as nat) < 6),
    ensures
        ekeep(kslot(d.s, j), kslot(d2.s, j)),
        kslot(d.s, j).chosen ==> d2.hold[j] == d.hold[j],
{
    hide(kaccess);
    hide(kdealloc);
    hide(kend);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(ekeep);
    hide(xstep);
    lemma_tc0(a, d);
    lemma_xstr_get(a, d);
    crate::watched_kcontractr::lemma_xhold_step(ch, a, d, ev, code, d2, j);
    match ev {
        TEv::Access(p, wr) => {
            lemma_cwt_tag_kind(a, d, p);
            lemma_kaccess_ekeep(d.s, xtag(d, p), wr, j);
            assert(d2.s == kaccess(d.s, xtag(d, p), wr, true).1) by {
                reveal(xstep);
            }
        },
        TEv::Dealloc(p) => {
            lemma_cwt_tag_kind(a, d, p);
            lemma_kaccess_ekeep(d.s, xtag(d, p), true, j);
            assert(d2.s == kaccess(d.s, xtag(d, p), true, true).1) by {
                reveal(xstep);
                reveal(kdealloc);
            }
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_kend_ekeep(d.s, d.tags[t as int], j);
                assert(d2.s == kend(d.s, d.tags[t as int]).1) by {
                    reveal(xstep);
                }
            } else {
                assert(d2 == d) by {
                    reveal(xstep);
                }
                reveal(ekeep);
            }
        },
        TEv::Retag(p, g) => {
            lemma_cwt_tag_kind(a, d, p);
            let c = xtag(d, p);
            let n = d.tags.len() as nat;
            lemma_xstep_retag(ch, d, p, g, code, d2);
            let s1 = cread(d.s, c, g).1;
            assert(ekeep(kslot(d.s, j), kslot(s1, j)) && !s1.lost && s1.tree_count == 0) by {
                if g.covers && !new_is_cell(g) {
                    lemma_kaccess_ekeep(d.s, c, false, j);
                    lemma_kaccess_keep(d.s, c, false, 0);
                } else {
                    reveal(ekeep);
                }
            }
            lemma_cnew_parts(ch(n), d, c, p, g, s1);
            let pl = cnb_plan(s1, c, g, ch(n));
            lemma_knb_slot_j(s1, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
                g.is_strong, ch(n), true, j);
            if !xadds(d, p, g) {
                assert(c == WATCHED_UNKNOWN_TAG);
            }
            assert(!kpick(pl, j)) by {
                reveal(knb_plan);
            }
            lemma_fill_e(kslot(s1, j), false, pl.anc, pl.tree, g.covers && !pl.is_cell, pl.interior, g.is_shared && !pl.is_cell,
                g.is_protected && !pl.is_cell, g.is_strong, s1.any_write);
            reveal(ekeep);
        },
        TEv::Expose(_) => {},
    }
}

// =============================================================================================
// The instance of a segment
// =============================================================================================

/// The setting of the argument for the segment from the head `l`, with the resets `rs` and the
/// window `l..e` of exposures its contract run can see: `ve` is a prefix of the virtual run, and
/// `trs` the run on it of the instance with the selection `y`, `tt` and the first `k` tags the
/// virtual run exposes.
pub open spec fn cvctx(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>, kk: nat,
    y: Option<nat>, tt: Option<nat>, ch: spec_fn(nat) -> u8, ve: Seq<TEv>, trs: Seq<XDrv>,
    codes: Seq<u8>) -> bool {
    let v = cvs(evs, b, nb, l, e, rs);
    &&& no_int(evs)
    &&& 0 <= b <= l <= e <= kk
    &&& e - l <= rs.len()
    &&& kk < evs.len()
    &&& tree_ok(evs.take(kk as int))
    &&& nb == tree_run(evs.take(b))->Ok_0.count
    &&& ve.len() <= evs.len()
    &&& ve == v.take(ve.len() as int)
    &&& xtrace(ch, ve, trs, codes)
    &&& ch == xch(y, tt, xsl(v, kk, trs[0].s.exposed_values, y, tt, trs[0].s.expose_slots))
}

/// The tags of the virtual run's selection are ones the contract run can have in an exposure
/// slot.
pub proof fn lemma_csl_live(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>,
    kk: nat, ev0: bool, y: Option<nat>, tt: Option<nat>, k: u8, x: nat)
    requires
        no_int(evs),
        0 <= b <= l <= e <= kk,
        kk <= evs.len(),
        tree_ok(evs.take(kk as int)),
        nb == tree_run(evs.take(b))->Ok_0.count,
        xsl(cvs(evs, b, nb, l, e, rs), kk, ev0, y, tt, k).contains(x),
    ensures
        clive_e(evs, nb, l, e, rs, x),
{
    let v = cvs(evs, b, nb, l, e, rs);
    let n = (evs.len() + 1) as nat;
    lemma_tsim_run(evs, ckeep(evs, b, nb, l, e, rs), n, kk as int);
    lemma_tree_take_ok(evs, e, kk as int);
    lemma_xsl_props(v, kk, ev0, y, tt, k);
    let el = xel(v, kk, ev0, y, tt);
    let lst = xexp_list(v, kk, el);
    let sl = xsl(v, kk, ev0, y, tt, k);
    lemma_xexp_live(evs, b, nb, l, e, rs, el, kk);
    let i = choose|i: int| 0 <= i < sl.len() && sl[i] == x;
    assert(sl[i] == lst[i]);
}

/// A retag that adds a tag pushes it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_xstep_adds(ch: spec_fn(nat) -> u8, d: XDrv, p: TPtr, g: Retag, code: u8,
    d2: XDrv)
    requires
        xstep(ch, d, TEv::Retag(p, g), code, d2),
    ensures
        xadds(d, p, g) ==> d2.tags.len() == d.tags.len() + 1,
        !xadds(d, p, g) ==> d2.tags.len() == d.tags.len(),
        forall|q: int| 0 <= q < d.tags.len() ==> #[trigger] d2.tags[q] == d.tags[q],
{
    hide(cnb_state);
    hide(cnb_plan);
    hide(cnb_tag);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(kaccess);
    hide(cnew);
    hide(xstep);
    lemma_xstep_retag(ch, d, p, g, code, d2);
    let c = xtag(d, p);
    let s1 = cread(d.s, c, g).1;
    lemma_cnew_parts(ch(d.tags.len() as nat), d, c, p, g, s1);
}

/// The facts of the instance of a segment at event `t`.
pub proof fn lemma_cv_at(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>, kk: nat,
    y: Option<nat>, tt: Option<nat>, ch: spec_fn(nat) -> u8, ve: Seq<TEv>, trs: Seq<XDrv>,
    codes: Seq<u8>, t: int)
    requires
        cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes),
        0 <= t <= ve.len(),
        t <= kk,
    ensures
        ({
            let v = cvs(evs, b, nb, l, e, rs);
            let av = tree_run(v.take(t))->Ok_0;
            let a = tree_run(evs.take(t))->Ok_0;
            &&& tree_ok(evs.take(t))
            &&& tree_ok(v.take(t))
            &&& ve.take(t) == v.take(t)
            &&& tsim(av, a)
            &&& cctx(av, trs[t])
            &&& trs[t].tags.len() == a.count
            &&& !trs[t].s.lost && trs[t].s.tree_count == 0
            &&& no_int(ve)
        }),
{
    let v = cvs(evs, b, nb, l, e, rs);
    let n = (evs.len() + 1) as nat;
    lemma_tree_take_ok(evs, t, kk as int);
    lemma_tsim_run(evs, ckeep(evs, b, nb, l, e, rs), n, t);
    assert(ve.take(t) =~= v.take(t));
    lemma_cvirt_no_int(evs, ckeep(evs, b, nb, l, e, rs), n);
    assert(no_int(ve)) by {
        assert forall|i: int| 0 <= i < ve.len() implies #[trigger] no_int_ev(ve[i]) by {
            assert(ve[i] == v[i]);
        }
    }
    lemma_cctx_run(ch, ve, trs, codes, t as nat);
    lemma_nolost_run(ch, ve, trs, codes, t as nat);
    lemma_cctx_get(tree_run(v.take(t))->Ok_0, trs[t]);
}

/// Before the head the instance fills no exposure slot: the tags it can put there are older
/// than the loop or created in the segment.
pub proof fn lemma_cv_nopick(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>,
    kk: nat, y: Option<nat>, tt: Option<nat>, ch: spec_fn(nat) -> u8, ve: Seq<TEv>,
    trs: Seq<XDrv>, codes: Seq<u8>, t: int)
    requires
        cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes),
        b <= t < l,
        t < ve.len(),
        ve[t] is Retag,
        xadds(trs[t], ve[t]->Retag_0, ve[t]->Retag_1),
    ensures
        !(2 <= ch(trs[t].tags.len() as nat) < 6),
{
    let v = cvs(evs, b, nb, l, e, rs);
    let n = trs[t].tags.len() as nat;
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, t);
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, t + 1);
    assert(xstep(ch, trs[t], ve[t], codes[t], trs[t + 1]));
    lemma_xstep_adds(ch, trs[t], ve[t]->Retag_0, ve[t]->Retag_1, codes[t], trs[t + 1]);
    lemma_tree_take_ok(evs, l, kk as int);
    lemma_tree_take_ok(evs, e, kk as int);
    lemma_count_grows(evs, b, t);
    lemma_count_grows(evs, t + 1, l);
    lemma_count_grows(evs, l, e);
    if 2 <= ch(n) < 6 {
        let sl = xsl(v, kk, trs[0].s.exposed_values, y, tt, trs[0].s.expose_slots);
        lemma_xch_e(y, tt, sl, n);
        lemma_csl_live(evs, b, nb, l, e, rs, kk, trs[0].s.exposed_values, y, tt,
            trs[0].s.expose_slots, n);
        if !(n < nb) {
            lemma_cknown_range(evs, nb, l, rs, e, n);
        }
    }
}

/// Before the head the instance keeps its exposure slots: no exposure is kept there, and it
/// fills none.
pub proof fn lemma_cv_still(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>,
    kk: nat, y: Option<nat>, tt: Option<nat>, ch: spec_fn(nat) -> u8, ve: Seq<TEv>,
    trs: Seq<XDrv>, codes: Seq<u8>, t: int, j: int)
    requires
        cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes),
        b <= t <= l,
        l <= ve.len(),
        2 <= j < 6,
    ensures
        ekeep(kslot(trs[b].s, j), kslot(trs[t].s, j)),
        kslot(trs[b].s, j).chosen ==> trs[t].hold[j] == trs[b].hold[j],
    decreases t - b,
{
    hide(ekeep);
    hide(cctx);
    if t == b {
        reveal(ekeep);
    } else {
        let u = t - 1;
        let v = cvs(evs, b, nb, l, e, rs);
        lemma_cv_still(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, u, j);
        lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, u);
        let ev = ve[u];
        assert(ev == v[u]);
        assert(!(ev is Expose));
        assert(no_int_ev(ev));
        assert(xstep(ch, trs[u], ev, codes[u], trs[u + 1]));
        if ev is Retag && xadds(trs[u], ev->Retag_0, ev->Retag_1) {
            lemma_cv_nopick(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, u);
        }
        lemma_estill_step(ch, tree_run(v.take(u))->Ok_0, trs[u], ev, codes[u], trs[u + 1], j);
        assert(u + 1 == t);
        reveal(ekeep);
    }
}

// =============================================================================================
// The instances
// =============================================================================================

/// The start of the code without exposure slots that the `k = 0` instance uses.
pub open spec fn cd00(d0: XDrv) -> XDrv {
    XDrv { s: KState { expose_slots: 0u8, ..d0.s }, ..d0 }
}

/// The verdict at `u` is the same in the run and in a virtual run, whose `W` and `T` agree before
/// it (the step of `lemma_cwt_run`, on a prefix the tree accepts up to `u`).
pub proof fn lemma_cwt_code(ch0: spec_fn(nat) -> u8, ch1: spec_fn(nat) -> u8, evs: Seq<TEv>,
    keep: spec_fn(int) -> bool, n: nat, e0: Seq<TEv>, tr0: Seq<XDrv>, codes0: Seq<u8>,
    e1: Seq<TEv>, tr1: Seq<XDrv>, codes1: Seq<u8>, u: nat)
    requires
        no_int(evs),
        n > evs.len(),
        e0.len() <= evs.len(),
        e1.len() <= evs.len(),
        e0 == evs.take(e0.len() as int),
        e1 == cvirt(evs, keep, n).take(e1.len() as int),
        xtrace(ch0, e0, tr0, codes0),
        xtrace(ch1, e1, tr1, codes1),
        cwt_ch(ch0, ch1),
        u < e0.len(),
        u < e1.len(),
        tree_ok(evs.take(u as int)),
    ensures
        codes1[u as int] == codes0[u as int],
        cwt(tr0[u + 1 as int], tr1[u + 1 as int]),
{
    hide(cwt);
    hide(xstep);
    let v = cvirt(evs, keep, n);
    lemma_cwt_run(ch0, ch1, evs, keep, n, e0, tr0, codes0, e1, tr1, codes1, u);
    lemma_tsim_run(evs, keep, n, u as int);
    assert(e0.take(u as int) =~= evs.take(u as int));
    assert(e1.take(u as int) =~= v.take(u as int));
    lemma_no_int_take(evs, e0.len() as int);
    lemma_cvirt_no_int(evs, keep, n);
    lemma_no_int_take(v, e1.len() as int);
    let a0 = tree_run(evs.take(u as int))->Ok_0;
    let a1 = tree_run(v.take(u as int))->Ok_0;
    theorem_kstruct(ch0, e0, tr0, codes0, u);
    theorem_kstruct(ch1, e1, tr1, codes1, u);
    lemma_no_int_take(evs, u as int);
    lemma_no_int_take(v, u as int);
    lemma_noint_main(evs.take(u as int));
    lemma_noint_main(v.take(u as int));
    lemma_nolost_run(ch0, e0, tr0, codes0, u);
    lemma_nolost_run(ch1, e1, tr1, codes1, u);
    lemma_xstr_get(a1, tr1[u as int]);
    lemma_count_bound(v.take(u as int));
    assert(e0[u as int] == evs[u as int]);
    assert(e1[u as int] == v[u as int]);
    assert(no_int_ev(evs[u as int]));
    assert(xstep(ch0, tr0[u as int], e0[u as int], codes0[u as int], tr0[u + 1 as int]));
    assert(xstep(ch1, tr1[u as int], e1[u as int], codes1[u as int], tr1[u + 1 as int]));
    assert(cwt_ev_pre(ch0, ch1, a0, a1, tr0[u as int], tr1[u as int], evs[u as int], v[u as int],
        n, codes0[u as int], tr0[u + 1 as int], codes1[u as int], tr1[u + 1 as int]));
    lemma_cwt_step(ch0, ch1, a0, a1, tr0[u as int], tr1[u as int], evs[u as int], v[u as int], n,
        codes0[u as int], tr0[u + 1 as int], codes1[u as int], tr1[u + 1 as int]);
}

/// The `k = 0` instance of theorem 20 for the run, with its selection.
pub proof fn lemma_kinst0(evs: Seq<TEv>, d0: XDrv) -> (r: (
    Option<nat>,
    Option<nat>,
    nat,
    Seq<XDrv>,
    Seq<u8>,
    nat,
))
    requires
        xinit(d0),
        no_int(evs),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
    ensures
        ({
            let (y, tt, tp, tr0, codes0, m) = r;
            let kk = (evs.len() - 1) as nat;
            &&& xsel_ok(evs, kk, y, tt, tp)
            &&& xinit(cd00(d0))
            &&& xreport(xch(y, tt, xsl(evs, kk, d0.s.exposed_values, y, tt, 0u8)), evs, tr0, codes0,
                m, cd00(d0))
        }),
{
    hide(xreport);
    let kk = (evs.len() - 1) as nat;
    let d00 = cd00(d0);
    assert(xinit(d00));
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
    let r = lemma_xbuild(evs, kk, d00, y, tt, tp, kk);
    let sl = xsl(evs, kk, d00.s.exposed_values, y, tt, d00.s.expose_slots);
    let ch = xch(y, tt, sl);
    lemma_xsl_props(evs, kk, d00.s.exposed_values, y, tt, d00.s.expose_slots);
    lemma_xch_targets(y, tt, sl);
    let (fail, m, tr, codes) = r;
    if fail {
        assert(xreport(ch, evs, tr, codes, m, d00)) by {
            reveal(xreport);
        }
        (y, tt, tp, tr, codes, m)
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
        assert(xreport(ch, evs, tr2, codes2, kk, d00)) by {
            reveal(xreport);
        }
        (y, tt, tp, tr2, codes2, kk)
    }
}

/// Two instances' codes have the same `W` bits.
pub open spec fn cwbits(d0: XDrv, d1: XDrv) -> bool {
    &&& d0.tags.len() == d1.tags.len()
    &&& forall|q: int| 0 <= q < d0.tags.len() ==> #[trigger] cwbit(d0.tags[q]) == cwbit(d1.tags[q])
}

/// The instance of a segment, over the first `i` events of its virtual run (up to the report at
/// `m` of the `k = 0` instance): it exists, its `W` and `T` behave as the `k = 0` instance's, so
/// it reports `OK` before `m` and reports at `m`.
pub proof fn lemma_kinst6(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>,
    d0: XDrv, y: Option<nat>, tt: Option<nat>, tp: nat, tr0: Seq<XDrv>, codes0: Seq<u8>, m: nat,
    i: nat) -> (r: (Seq<XDrv>, Seq<u8>))
    requires
        xinit(d0),
        no_int(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        xsel_ok(evs, (evs.len() - 1) as nat, y, tt, tp),
        xreport(xch(y, tt, xsl(evs, (evs.len() - 1) as nat, d0.s.exposed_values, y, tt, 0u8)),
            evs, tr0, codes0, m, cd00(d0)),
        0 <= b <= l <= e <= evs.len() - 1,
        e - l <= rs.len(),
        nb == tree_run(evs.take(b))->Ok_0.count,
        i <= m + 1,
    ensures
        ({
            let kk = (evs.len() - 1) as nat;
            let v = cvs(evs, b, nb, l, e, rs);
            let ch = xch(y, tt, xsl(v, kk, d0.s.exposed_values, y, tt, d0.s.expose_slots));
            &&& r.0[0] == d0
            &&& cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, v.take(i as int), r.0, r.1)
            &&& forall|q: int| 0 <= q < i && q < m ==> #[trigger] r.1[q] == WATCHED_OK
            &&& i == m + 1 ==> r.1[m as int] != WATCHED_OK
            &&& forall|t: int| 0 <= t <= i && t <= kk ==> #[trigger] cwt(tr0[t], r.0[t])
            &&& forall|t: int| 0 <= t <= i && t <= kk ==> #[trigger] cwbits(tr0[t], r.0[t])
        }),
{
    hide(cwt);
    hide(xstep);
    hide(cwbits);
    let kk = (evs.len() - 1) as nat;
    let n = (evs.len() + 1) as nat;
    let keep = ckeep(evs, b, nb, l, e, rs);
    let v = cvs(evs, b, nb, l, e, rs);
    let ev0 = d0.s.exposed_values;
    let k = d0.s.expose_slots;
    let sl0 = xsl(evs, kk, ev0, y, tt, 0u8);
    let sl1 = xsl(v, kk, ev0, y, tt, k);
    let ch0 = xch(y, tt, sl0);
    let ch1 = xch(y, tt, sl1);
    let e0 = evs.take(m as int + 1);
    assert(evs.drop_last() =~= evs.take(kk as int));
    assert(cd00(d0).s.exposed_values == ev0);
    assert(m < evs.len() && xtrace(ch0, e0, tr0, codes0) && codes0[m as int] != WATCHED_OK);
    assert(forall|q: int| 0 <= q < m ==> #[trigger] codes0[q] == WATCHED_OK);
    lemma_tsim_run(evs, keep, n, kk as int);
    lemma_cvirt_xtt(evs, keep, n, kk, tt, tp);
    lemma_cvirt_xtgt(evs, keep, n, kk, y, tt);
    lemma_xsl_props(evs, kk, ev0, y, tt, 0u8);
    lemma_xsl_props(v, kk, ev0, y, tt, k);
    assert(k <= 4);
    lemma_cwt_ch_xch(y, tt, sl0, sl1);
    let i1 = if i <= kk {
        i
    } else {
        kk
    };
    let (fail, m1, tr1, codes1) = lemma_xbuild(v, kk, d0, y, tt, tp, i1);
    if fail {
        let e1 = v.take(m1 as int + 1);
        if m1 < m {
            lemma_tree_take_ok(evs, m1 as int, kk as int);
            lemma_cwt_code(ch0, ch1, evs, keep, n, e0, tr0, codes0, e1, tr1, codes1, m1);
            assert(false);
        }
        if m1 > m {
            lemma_tree_take_ok(evs, m as int, kk as int);
            lemma_cwt_code(ch0, ch1, evs, keep, n, e0, tr0, codes0, e1, tr1, codes1, m);
            assert(false);
        }
        assert(m1 == m && i == m + 1);
        assert forall|t: int| 0 <= t <= i && t <= kk implies #[trigger] cwt(tr0[t], tr1[t]) by {
            lemma_tree_take_ok(evs, t, kk as int);
            lemma_cwt_run(ch0, ch1, evs, keep, n, e0, tr0, codes0, e1, tr1, codes1, t as nat);
        }
        assert forall|t: int| 0 <= t <= i && t <= kk implies #[trigger] cwbits(tr0[t], tr1[t]) by {
            lemma_tree_take_ok(evs, t, kk as int);
            lemma_cwbit_run(ch0, ch1, evs, keep, n, e0, tr0, codes0, e1, tr1, codes1, t as nat);
            reveal(cwbits);
        }
        (tr1, codes1)
    } else if i1 == i {
        let e1 = v.take(i as int);
        if i == m + 1 {
            lemma_tree_take_ok(evs, m as int, kk as int);
            lemma_cwt_code(ch0, ch1, evs, keep, n, e0, tr0, codes0, e1, tr1, codes1, m);
            assert(false);
        }
        assert forall|t: int| 0 <= t <= i && t <= kk implies #[trigger] cwt(tr0[t], tr1[t]) by {
            lemma_tree_take_ok(evs, t, kk as int);
            lemma_cwt_run(ch0, ch1, evs, keep, n, e0, tr0, codes0, e1, tr1, codes1, t as nat);
        }
        assert forall|t: int| 0 <= t <= i && t <= kk implies #[trigger] cwbits(tr0[t], tr1[t]) by {
            lemma_tree_take_ok(evs, t, kk as int);
            lemma_cwbit_run(ch0, ch1, evs, keep, n, e0, tr0, codes0, e1, tr1, codes1, t as nat);
            reveal(cwbits);
        }
        (tr1, codes1)
    } else {
        // The last event: the run's last event is no exposure, and the virtual run's is it.
        assert(i == kk + 1 && m == kk);
        let ev = evs[kk as int];
        assert(!(ev is Expose));
        assert(v[kk as int] == ev);
        let d = tr1[kk as int];
        let nx = xnext(ch1, d, ev);
        lemma_xnext_step(ch1, d, ev);
        assert(v.take(kk as int).len() == kk);
        lemma_xtrace_push(ch1, v.take(kk as int), tr1, codes1, ev, nx.0, nx.1);
        assert(v.take(kk as int).push(ev) =~= v.take(i as int));
        let tr2 = tr1.push(nx.1);
        let codes2 = codes1.push(nx.0);
        let e1 = v.take(i as int);
        assert(xtrace(ch1, e1, tr2, codes2));
        lemma_cwt_code(ch0, ch1, evs, keep, n, e0, tr0, codes0, e1, tr2, codes2, kk);
        assert forall|q: int| 0 <= q < i && q < m implies #[trigger] codes2[q] == WATCHED_OK by {
            assert(codes2[q] == codes1[q]);
        }
        assert forall|t: int| 0 <= t <= i && t <= kk implies #[trigger] cwt(tr0[t], tr2[t]) by {
            lemma_tree_take_ok(evs, t, kk as int);
            lemma_cwt_run(ch0, ch1, evs, keep, n, e0, tr0, codes0, e1, tr2, codes2, t as nat);
        }
        assert forall|t: int| 0 <= t <= i && t <= kk implies #[trigger] cwbits(tr0[t], tr2[t]) by {
            lemma_tree_take_ok(evs, t, kk as int);
            lemma_cwbit_run(ch0, ch1, evs, keep, n, e0, tr0, codes0, e1, tr2, codes2, t as nat);
            reveal(cwbits);
        }
        (tr2, codes2)
    }
}

// =============================================================================================
// The head
// =============================================================================================

/// One event keeps the number of exposure slots and `exposed_values`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_kconst_step(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, ev: TEv, code: u8,
    d2: XDrv)
    requires
        cctx(a, d),
        !d.s.lost,
        no_int_ev(ev),
        xstep(ch, d, ev, code, d2),
    ensures
        d2.s.expose_slots == d.s.expose_slots,
        d2.s.exposed_values == d.s.exposed_values,
{
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(cctx);
    lemma_cctx_get(a, d);
    lemma_tc0(a, d);
    let s = d.s;
    match ev {
        TEv::Access(p, wr) => {
            lemma_xtag_known(a, d, p);
            lemma_kaccess_keep(s, xtag(d, p), wr, 0);
        },
        TEv::Dealloc(p) => {
            lemma_xtag_known(a, d, p);
            reveal(kdealloc);
            lemma_kaccess_keep(s, xtag(d, p), true, 0);
        },
        TEv::Expose(p) => {
            lemma_kexpose_keep(s, xtag(d, p));
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_kend_flags(s, d.tags[t as int]);
            }
        },
        TEv::Retag(p, g) => {
            lemma_xtag_known(a, d, p);
            let c = xtag(d, p);
            let n = d.tags.len() as nat;
            lemma_xstep_retag(ch, d, p, g, code, d2);
            let s1 = cread(s, c, g).1;
            assert(!s1.lost && s1.tree_count == 0 && s1.expose_slots == s.expose_slots
                && s1.exposed_values == s.exposed_values) by {
                if g.covers && !new_is_cell(g) {
                    lemma_kaccess_keep(s, c, false, 0);
                }
            }
            lemma_cnew_parts(ch(n), d, c, p, g, s1);
            if c == WATCHED_UNKNOWN_TAG {
                lemma_cnb_unknown(s1, g, ch(n));
            } else {
                lemma_cnb_known6(s1, c, g, ch(n));
            }
        },
    }
}

/// The number of exposure slots and `exposed_values` along a run.
pub proof fn lemma_kconst_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        m <= evs.len(),
        tree_ok(evs.take(m as int)),
    ensures
        tr[m as int].s.expose_slots == tr[0].s.expose_slots,
        tr[m as int].s.exposed_values == tr[0].s.exposed_values,
    decreases m,
{
    if m > 0 {
        let k = (m - 1) as nat;
        let cur = evs.take(m as int);
        assert(cur.drop_last() =~= evs.take(k as int));
        lemma_tree_prefix(cur);
        lemma_kconst_run(ch, evs, tr, codes, k);
        lemma_cctx_run(ch, evs, tr, codes, k);
        lemma_nolost_run(ch, evs, tr, codes, k);
        assert(xstep(ch, tr[k as int], evs[k as int], codes[k as int], tr[k + 1 as int]));
        assert(no_int_ev(evs[k as int]));
        lemma_kconst_step(ch, tree_run(evs.take(k as int))->Ok_0, tr[k as int], evs[k as int],
            codes[k as int], tr[m as int]);
    }
}

/// Slot `j` at the head `l` (`lemma_chead_hold`, with exposure slots).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_chead_hold6(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, b: nat, l: nat, j: int)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        a5_frames(evs),
        b <= l <= evs.len(),
        tree_ok(evs.take(l as int)),
        forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK,
        cl4(evs, b, l),
        0 <= j < 6,
    ensures
        ({
            let nb = tr[b as int].tags.len();
            let x = kslot(tr[l as int].s, j);
            let h = tr[l as int].hold[j];
            &&& nb == tree_run(evs.take(b as int))->Ok_0.count
            &&& tr[l as int].tags.len() == tree_run(evs.take(l as int))->Ok_0.count
            &&& kslot(tr[b as int].s, j).chosen ==> x.chosen && h < nb
            &&& x.chosen ==> h < tr[l as int].tags.len()
            &&& x.chosen && !kslot(tr[b as int].s, j).chosen ==> nb <= h && !x.protected
        }),
{
    hide(cctx);
    let ab = tree_run(evs.take(b as int))->Ok_0;
    let al = tree_run(evs.take(l as int))->Ok_0;
    lemma_tree_take_ok(evs, b as int, l as int);
    lemma_cctx_run(ch, evs, tr, codes, b);
    lemma_cctx_run(ch, evs, tr, codes, l);
    lemma_cctx_get(ab, tr[b as int]);
    lemma_cctx_get(al, tr[l as int]);
    lemma_xhold_run6(ch, evs, tr, codes, b, l, j);
    lemma_nolost_run(ch, evs, tr, codes, l);
    let x = kslot(tr[l as int].s, j);
    let h = tr[l as int].hold[j];
    if x.chosen && !kslot(tr[b as int].s, j).chosen {
        let pend = theorem_kperm(ch, evs, tr, codes, l);
        lemma_xprel_get(al, tr[l as int], pend);
        assert(xperm_j(al, tr[l as int], pend, j));
        if tr[l as int].s.cell & kbit(j) != 0u8 {
            return;
        }
        lemma_xstr_get(al, tr[l as int]);
        assert(xslot_ok(al, tr[l as int], j));
        assert(al.nodes[h].main);
        assert(x.tree == 0);
        lemma_xsr_prot(x, of_node(al.nodes[h]), pend & kbit(j) != 0u8);
        assert(!al.nodes[h].protected);
    }
}

/// The state the head takes its choices from: the iteration's end for `W` and `T`, the snapshot
/// for the exposure slots.
pub open spec fn kmix(e: KState, x: KState) -> KState {
    KState { e1: e.e1, e2: e.e2, e3: e.e3, e4: e.e4, ..x }
}

/// The contract run's start at the head, from the snapshot `dp` and the instance's state `dh`
/// there.
pub open spec fn chead6(dp: XDrv, dh: XDrv, common: u8, writers: u8, may: u8, inits: u8) -> XDrv {
    chead(dp, XDrv { s: kmix(dp.s, dh.s), ..dh }, dp.tags.len() as nat, common, writers, may, inits)
}

/// The contract run's state `dk` before event `t` knows exactly the tags `cknown` names.
pub open spec fn cknows(evs: Seq<TEv>, nb: nat, l: int, rs: Seq<bool>, t: int, dk: XDrv) -> bool {
    forall|q: nat| q < dk.tags.len() ==> (#[trigger] clive(dk, q)) == cknown(evs, nb, l, rs, t, q)
}

/// The `W` and `T` slots of the instance move forward from the entry to the head.
pub proof fn lemma_kmono_wt(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    b: nat, l: nat, j: int)
    requires
        xtrace(ch, evs, tr, codes),
        b <= l <= evs.len(),
        tree_ok(evs.take(l as int)),
        forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK,
        forall|m: int|
            b <= m < l && #[trigger] evs[m] is EndProt ==> evs[m]->EndProt_0 >= tree_run(evs.take(
                b as int))->Ok_0.count,
        0 <= j < 6,
        kslot(tr[b as int].s, j).chosen,
    ensures
        kmono2(kslot(tr[b as int].s, j), kslot(tr[l as int].s, j)),
{
    hide(kmono2);
    assert forall|m: int| b <= m < l implies #[trigger] xends(tr[m], evs[m]) & kbit(j) == 0u8 by {
        lemma_tree_take_ok(evs, m, l as int);
        lemma_xends_late(ch, evs, tr, codes, b, m as nat, j);
    }
    lemma_kfw_run(ch, evs, tr, codes, b, l, j);
}

/// The contract run's start at the head `l` is related to the instance of the segment there,
/// is a state the head produces, and knows the tags older than the loop.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_chead6(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>,
    kk: nat, y: Option<nat>, tt: Option<nat>, ch: spec_fn(nat) -> u8, ve: Seq<TEv>,
    trs: Seq<XDrv>, codes: Seq<u8>, common: u8, writers: u8, may: u8, inits: u8)
    requires
        cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes),
        a5_frames(evs),
        l <= ve.len(),
        forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK,
        cl2(evs, b as nat, l as nat),
        cl4(evs, b as nat, l as nat),
        klatch(kmix(trs[b].s, trs[l].s), trs[b].s, common, writers, may, inits),
    ensures
        ({
            let dk = chead6(trs[b], trs[l], common, writers, may, inits);
            &&& trs[b].tags.len() == nb
            &&& khead_result(trs[b].s, dk.s)
            &&& crel6(tree_run(cvs(evs, b, nb, l, e, rs).take(l))->Ok_0, trs[l], dk)
            &&& cknows(evs, nb, l, rs, l, dk)
        }),
{
    hide(khv);
    hide(kseq);
    hide(ksim);
    hide(kmono2);
    hide(crel_v);
    hide(cctx);
    hide(khead_result);
    hide(klatch);
    hide(ekeep);
    hide(khead_slot);
    let v = cvs(evs, b, nb, l, e, rs);
    let n = (evs.len() + 1) as nat;
    let keep = ckeep(evs, b, nb, l, e, rs);
    let dc = trs[l];
    let ep = trs[b];
    let dk = chead6(ep, dc, common, writers, may, inits);
    let es = ep.s;
    let x = dc.s;
    let xm = kmix(es, x);
    let hs = dk.s;
    let a = tree_run(v.take(l))->Ok_0;
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, b);
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, l);
    assert(ep.tags.len() == nb);
    lemma_cctx_get(a, dc);
    // The hypotheses on the prefix of the virtual run.
    lemma_cvirt_a5(evs, keep, n);
    lemma_a5_prefix(v, ve.len());
    lemma_tree_take_ok(evs, l, kk as int);
    lemma_tree_take_ok(evs, b, kk as int);
    lemma_cvirt_cl2(evs, keep, n, b as nat, l as nat);
    lemma_cvirt_cl4(evs, keep, n, b as nat, l as nat);
    assert(ve.take(b) =~= v.take(b));
    assert(ve.take(l) =~= v.take(l));
    assert forall|m: int| b <= m < l && #[trigger] ve[m] is EndProt implies ve[m]->EndProt_0
        >= tree_run(ve.take(b))->Ok_0.count by {
        assert(ve[m] == v[m]);
    }
    assert(cl4(ve, b as nat, l as nat));
    lemma_kraw_ok_run(ch, ve, trs, codes, b as nat);
    lemma_kraw_ok_run(ch, ve, trs, codes, l as nat);
    lemma_kflags_run(ch, ve, trs, codes, b as nat, l as nat);
    lemma_kconst_run(ch, ve, trs, codes, b as nat);
    lemma_kconst_run(ch, ve, trs, codes, l as nat);
    if es.w.chosen {
        assert(kslot(es, 0).chosen);
        lemma_kmono_wt(ch, ve, trs, codes, b as nat, l as nat, 0);
    }
    if es.t.chosen {
        assert(kslot(es, 1).chosen);
        lemma_kmono_wt(ch, ve, trs, codes, b as nat, l as nat, 1);
    }
    lemma_kmono2_refl_trans(es.e1, es.e1, es.e1);
    lemma_kmono2_refl_trans(es.e2, es.e2, es.e2);
    lemma_kmono2_refl_trans(es.e3, es.e3, es.e3);
    lemma_kmono2_refl_trans(es.e4, es.e4, es.e4);
    theorem_khead_cover(es, xm, common, writers, may, inits);
    lemma_khv_fields(es, xm, common, writers, may, inits);
    lemma_khv_flags(es, xm, common, writers, may, inits);
    lemma_cctx_cell3(tree_run(v.take(b))->Ok_0, ep);
    assert(hs == khv(es, xm, common, writers, may, inits));
    // The tags.
    assert(dk.tags.len() == dc.tags.len());
    assert forall|q: int| 0 <= q < dk.tags.len() implies #[trigger] dk.tags[q] == dc.tags[q]
        || dk.tags[q] == WATCHED_UNKNOWN_TAG by {}
    assert forall|q: nat, u: nat|
        q < a.count && clive(dk, q) && #[trigger] a.nodes[q].ancestors.contains(u) implies clive(
        dk, u) by {
        assert(q < nb);
        assert(u <= q) by {
            reveal(ti);
        }
        lemma_ccode_known(a, dc, u);
    }
    assert forall|q: nat| q < dk.tags.len() implies (#[trigger] clive(dk, q)) == cknown(evs, nb, l,
        rs, l, q) by {
        if q < nb {
            lemma_ccode_known(a, dc, q);
        }
    }
    // `W` and `T`.
    assert forall|j: int| 0 <= j < 2 implies #[trigger] crel_slot(dc, dk, j) by {
        lemma_chead_hold6(ch, ve, trs, codes, b as nat, l as nat, j);
        let ej = kslot(es, j);
        let xj = kslot(x, j);
        let yj = kslot(hs, j);
        let h = dc.hold[j];
        let live = clive(dk, h);
        assert(kslot(xm, j) == xj);
        if ej.chosen {
            lemma_ccode_known(a, dc, h);
            assert(live);
        }
        if !ej.chosen && xj.chosen {
            assert(dk.tags[h as int] == WATCHED_UNKNOWN_TAG);
        }
        lemma_chead_v(ej, xj, yj, live, h);
    }
    // The exposure slots.
    assert forall|j: int| 2 <= j < 6 implies #[trigger] crel_eslot(dc, dk, j) by {
        lemma_cv_still(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, l, j);
        reveal(ekeep);
        let ej = kslot(es, j);
        let xj = kslot(x, j);
        let yj = kslot(hs, j);
        assert(kslot(xm, j) == ej);
        reveal(khead_slot);
        assert(yj.chosen == ej.chosen && yj.anc == ej.anc && yj.exposed == ej.exposed);
        if xj.chosen {
            let h = dc.hold[j];
            assert(h == ep.hold[j]);
            lemma_cctx_get(tree_run(v.take(b))->Ok_0, ep);
            assert(h < nb);
            lemma_ccode_known(a, dc, h);
        }
    }
    assert(crel_slot(dc, dk, 0) && crel_slot(dc, dk, 1));
    assert(hs.tree_count == 0 && !hs.lost);
    assert(hs.expose_slots == dc.s.expose_slots);
    assert(hs.exposed_values == dc.s.exposed_values);
}

// =============================================================================================
// The segment's contract run
// =============================================================================================

/// An exposure is feasible alike in two related states.
pub proof fn lemma_kexpose_feas6(a: AbsState, dc: XDrv, dk: XDrv, c: u8)
    requires
        crel6(a, dc, dk),
    ensures
        kexpose(dk.s, c, true).0 == kexpose(dc.s, c, true).0,
{
    lemma_crel6_get(a, dc, dk, 0);
    assert(crel_eslot(dc, dk, 2) && crel_eslot(dc, dk, 3) && crel_eslot(dc, dk, 4) && crel_eslot(
        dc, dk, 5));
}

/// The facts of `cev_pre6` but the choice of a retag.
pub open spec fn cev_pre_code6(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv) -> bool {
    &&& cctx(a, dc)
    &&& crel6(a, dc, dk)
    &&& no_int_ev(ev)
    &&& xstep(ch, dc, ev, codec, dc2)
    &&& cstep(chk, dk, ev, rs, codek, dk2)
    &&& codek == WATCHED_OK
    &&& ev is Retag && cptag(dk, ev->Retag_0, rs) == WATCHED_UNKNOWN_TAG ==> cnoe(cnb_plan(cread(
        dc.s, xtag(dc, ev->Retag_0), ev->Retag_1).1, xtag(dc, ev->Retag_0), ev->Retag_1, ch(
        dc.tags.len() as nat)))
    &&& ev is Expose ==> cptag(dk, ev->Expose_0, rs) == xtag(dc, ev->Expose_0)
}

/// The contract run's verdict at an event does not depend on its choices: its `OK` gives the
/// instance's (`lemma_csim_code`, with exposure slots).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_code6(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv)
    requires
        cev_pre_code6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
    ensures
        codec == WATCHED_OK,
{
    hide(cev_post6);
    hide(crel6);
    hide(cctx);
    hide(xstep);
    hide(kaccess);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    let n = dc.tags.len() as nat;
    let want = if ev is Retag {
        cchoice(cread(dc.s, xtag(dc, ev->Retag_0), ev->Retag_1).1, xtag(dc, ev->Retag_0),
            ev->Retag_1, ch(n))
    } else {
        0u8
    };
    let chk2 = |x: nat| if x == n { want } else { chk(x) };
    let dk3 = cnext2(chk2, dk, ev, rs);
    let dr = if rs {
        creset(dk, ev)
    } else {
        dk
    };
    assert(xnext(chk2, dr, ev).0 == xnext(chk, dr, ev).0);
    assert(cstep(chk2, dk, ev, rs, codek, dk3));
    assert(cev_pre6(ch, chk2, a, dc, dk, ev, rs, codec, dc2, codek, dk3));
    lemma_csim_step6(ch, chk2, a, dc, dk, ev, rs, codec, dc2, codek, dk3);
    reveal(cev_post6);
}

/// The contract run's state before event `t` of the segment: related to the instance, knowing
/// the tags `cknown` names.
pub open spec fn cinv6(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>,
    trs: Seq<XDrv>, t: int, dk: XDrv) -> bool {
    &&& crel6(tree_run(cvs(evs, b, nb, l, e, rs).take(t))->Ok_0, trs[t], dk)
    &&& cknows(evs, nb, l, rs, t, dk)
}

/// The choice of the contract run at the retag `t` is the one `cev_pre6` needs.
pub open spec fn cagree_at(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, ev: TEv, d: XDrv)
    -> bool {
    ev is Retag && xadds(d, ev->Retag_0, ev->Retag_1) ==> chk(d.tags.len() as nat) == cchoice(
        cread(d.s, xtag(d, ev->Retag_0), ev->Retag_1).1, xtag(d, ev->Retag_0), ev->Retag_1, ch(
        d.tags.len() as nat))
}

/// An exposure the contract run cannot see: its tag there is unknown, the virtual run has no
/// event, and the relation holds after it.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cseg6_mixed(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>,
    kk: nat, y: Option<nat>, tt: Option<nat>, ch: spec_fn(nat) -> u8, ve: Seq<TEv>,
    trs: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, t: int, dk: XDrv)
    requires
        cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes),
        l <= t < e,
        t < ve.len(),
        evs[t] is Expose,
        !cvisible(evs, nb, l, rs, t),
        cinv6(evs, b, nb, l, e, rs, trs, t, dk),
    ensures
        ({
            let r = cnext_st(chk, dk, evs[t], rs[t - l]);
            &&& cstep(chk, dk, evs[t], rs[t - l], r.0, r.1)
            &&& r.0 == WATCHED_OK
            &&& codes[t] == WATCHED_OK
            &&& t + 1 <= kk ==> cinv6(evs, b, nb, l, e, rs, trs, t + 1, r.1)
        }),
{
    hide(crel6);
    hide(cctx);
    hide(kexpose);
    hide(cknown);
    let v = cvs(evs, b, nb, l, e, rs);
    let nn = (evs.len() + 1) as nat;
    let ev = evs[t];
    let p = ev->Expose_0;
    let rt = rs[t - l];
    let a = tree_run(v.take(t))->Ok_0;
    let dc = trs[t];
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, t);
    lemma_crel6_get(a, dc, dk, 0);
    assert(v[t] == TEv::EndProt(nn));
    assert(ve[t] == v[t]);
    assert(xstep(ch, dc, ve[t], codes[t], trs[t + 1]));
    lemma_count_bound(evs.take(t));
    assert(codes[t] == WATCHED_OK && trs[t + 1] == dc);
    let dr = if rt {
        creset(dk, ev)
    } else {
        dk
    };
    lemma_creset_parts(dk, ev, p);
    assert(no_int_ev(evs[t]));
    assert(dk.tags.len() == tree_run(evs.take(t))->Ok_0.count);
    assert(xtag(dr, p) == WATCHED_UNKNOWN_TAG) by {
        match p {
            TPtr::Tag(pq) => {
                if pq < dk.tags.len() && !rt {
                    assert(!cknown(evs, nb, l, rs, t, pq));
                    assert(!clive(dk, pq));
                    assert(dr == dk);
                    assert(xtag(dk, p) == dk.tags[pq as int]);
                } else if pq < dk.tags.len() {
                    assert(cptag(dk, p, true) == WATCHED_UNKNOWN_TAG);
                } else {
                    assert(dr.tags.len() == dk.tags.len());
                }
            },
            TPtr::Unknown => {},
            TPtr::Int => {
                assert(false);
            },
        }
    }
    assert(cptag(dk, p, rt) == WATCHED_UNKNOWN_TAG);
    reveal(kexpose);
    let s2 = kexpose(dk.s, WATCHED_UNKNOWN_TAG, true).1;
    let r = cnext_st(chk, dk, ev, rt);
    assert(xfeasible(dr, ev));
    assert(cstep(chk, dk, ev, rt, r.0, r.1));
    lemma_cstep_plain(chk, dk, ev, rt, r.0, r.1);
    assert(r.1 == XDrv { s: s2, ..dk });
    lemma_csim_mixed6(a, dc, dk);
    if t + 1 <= kk {
        lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, t + 1);
        let cur = v.take(t + 1);
        assert(cur.drop_last() =~= v.take(t));
        assert(cur.last() == v[t]);
        lemma_tree_noop(a, nn);
        assert(tree_run(cur)->Ok_0 == a);
        assert forall|q: nat| q < r.1.tags.len() implies (#[trigger] clive(r.1, q)) == cknown(evs,
            nb, l, rs, t + 1, q) by {
            reveal(cknown);
            assert(clive(r.1, q) == clive(dk, q));
        }
    }
}

/// A retag of the segment from a tag the contract run does not know fills no exposure slot of the
/// instance: the instance puts there only tags the contract run knows from their creation.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cseg6_noe(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>,
    kk: nat, y: Option<nat>, tt: Option<nat>, ch: spec_fn(nat) -> u8, ve: Seq<TEv>,
    trs: Seq<XDrv>, codes: Seq<u8>, t: int, dk: XDrv)
    requires
        cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes),
        l <= t <= e,
        t < ve.len(),
        t - l < rs.len(),
        cinv6(evs, b, nb, l, e, rs, trs, t, dk),
        evs[t] is Retag,
        cptag(dk, evs[t]->Retag_0, rs[t - l]) == WATCHED_UNKNOWN_TAG,
    ensures
        ({
            let d = trs[t];
            let p = evs[t]->Retag_0;
            let g = evs[t]->Retag_1;
            cnoe(cnb_plan(cread(d.s, xtag(d, p), g).1, xtag(d, p), g, ch(d.tags.len() as nat)))
        }),
{
    hide(crel6);
    hide(cctx);
    hide(kaccess);
    hide(cread);
    let v = cvs(evs, b, nb, l, e, rs);
    let dc = trs[t];
    let ev = evs[t];
    let p = ev->Retag_0;
    let g = ev->Retag_1;
    let c = xtag(dc, p);
    let n = dc.tags.len() as nat;
    let rt = rs[t - l];
    let a = tree_run(v.take(t))->Ok_0;
    let s1 = cread(dc.s, c, g).1;
    let pl = cnb_plan(s1, c, g, ch(n));
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, t);
    lemma_crel6_get(a, dc, dk, 0);
    assert(no_int_ev(evs[t]));
    lemma_xtag_known(a, dc, p);
    if !cnoe(pl) {
        assert(2 <= ch(n) < 6 && c != WATCHED_UNKNOWN_TAG) by {
            reveal(knb_plan);
        }
        let pq = p->Tag_0;
        assert(p is Tag && pq < n);
        let sl = xsl(v, kk, trs[0].s.exposed_values, y, tt, trs[0].s.expose_slots);
        lemma_xch_e(y, tt, sl, n);
        lemma_csl_live(evs, b, nb, l, e, rs, kk, trs[0].s.exposed_values, y, tt,
            trs[0].s.expose_slots, n);
        lemma_tree_take_ok(evs, l, kk as int);
        lemma_tree_take_ok(evs, e, kk as int);
        lemma_count_grows(evs, b, l);
        lemma_count_grows(evs, l, t);
        assert(n >= nb);
        if t < e {
            lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, t + 1);
            assert(ve[t] == v[t] && v[t] == ev);
            assert(xstep(ch, dc, ve[t], codes[t], trs[t + 1]));
            lemma_xstep_adds(ch, dc, p, g, codes[t], trs[t + 1]);
            lemma_cknown_created(evs, nb, l, rs, t, e);
            assert(cknown(evs, nb, l, rs, t + 1, n));
            assert(cknown(evs, nb, l, rs, t, pq) && !rt);
            assert(clive(dk, pq));
            assert(cptag(dk, p, rt) == dk.tags[pq as int]);
        } else {
            lemma_cknown_range(evs, nb, l, rs, e, n);
        }
    }
}

/// The contract run's knowledge of tags after an event of the segment.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cknows_step(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>,
    kk: nat, y: Option<nat>, tt: Option<nat>, ch: spec_fn(nat) -> u8, ve: Seq<TEv>,
    trs: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, t: int, dk: XDrv, code: u8,
    dk2: XDrv)
    requires
        cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes),
        l <= t,
        t + 1 <= kk,
        t + 1 <= ve.len(),
        t - l < rs.len(),
        cinv6(evs, b, nb, l, e, rs, trs, t, dk),
        cstep(chk, dk, evs[t], rs[t - l], code, dk2),
        dk2.tags.len() == trs[t + 1].tags.len(),
        forall|q: int| 0 <= q < dk.tags.len() ==> #[trigger] dk2.tags[q] == dk.tags[q],
    ensures
        cknows(evs, nb, l, rs, t + 1, dk2),
{
    hide(crel6);
    hide(cctx);
    hide(kaccess);
    hide(cnew);
    hide(cnb_state);
    hide(cnb_plan);
    hide(cnb_tag);
    let v = cvs(evs, b, nb, l, e, rs);
    let dc = trs[t];
    let ev = evs[t];
    let rt = rs[t - l];
    let a = tree_run(v.take(t))->Ok_0;
    let n = dk.tags.len() as nat;
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, t);
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, t + 1);
    lemma_crel6_get(a, dc, dk, 0);
    lemma_tree_take_ok(evs, t + 1, kk as int);
    let at = tree_run(evs.take(t))->Ok_0;
    let cur = evs.take(t + 1);
    assert(cur.drop_last() =~= evs.take(t));
    assert(cur.last() == ev);
    lemma_ti_run(evs.take(t));
    lemma_count_step(at, ev);
    assert forall|q: nat| q < dk2.tags.len() implies (#[trigger] clive(dk2, q)) == cknown(evs, nb,
        l, rs, t + 1, q) by {
        if q < n {
            assert(clive(dk2, q) == clive(dk, q));
            assert(clive(dk, q) == cknown(evs, nb, l, rs, t, q));
        } else {
            assert(q == n && ev is Retag);
            let p = ev->Retag_0;
            let g = ev->Retag_1;
            lemma_cstep_retag(chk, dk, p, g, rt, code, dk2);
            let ck = cptag(dk, p, rt);
            let s1k = cread(dk.s, ck, g).1;
            lemma_cnew_parts(chk(n), dk, ck, p, g, s1k);
            assert(xadds(dk, p, g));
            assert(no_int_ev(evs[t]));
            let pq = p->Tag_0;
            assert(p is Tag && pq < n);
            assert(dk2.tags[q as int] == cnb_tag(s1k, ck, g, chk(n)));
            lemma_ccode_known(a, dc, pq);
            lemma_crel6_get(a, dc, dk, pq);
            assert(ck <= 0xCDu8 || ck == WATCHED_UNKNOWN_TAG);
            assert(!s1k.lost && s1k.tree_count == 0) by {
                reveal(cread);
                if g.covers && !new_is_cell(g) {
                    lemma_kaccess_keep(dk.s, ck, false, 0);
                }
            }
            if ck == WATCHED_UNKNOWN_TAG {
                lemma_cnb_unknown(s1k, g, chk(n));
            } else {
                lemma_cnb_known6(s1k, ck, g, chk(n));
            }
            if cknown(evs, nb, l, rs, t, q) {
                lemma_tree_take_ok(evs, l, kk as int);
                lemma_tree_take_ok(evs, t, kk as int);
                lemma_count_grows(evs, b, l);
                lemma_cknown_range(evs, nb, l, rs, t, q);
            }
            assert(clive(dk, pq) == cknown(evs, nb, l, rs, t, pq));
            assert(clive(dk2, q) == (ck != WATCHED_UNKNOWN_TAG));
        }
    }
}

/// An event of the segment the virtual run keeps: the contract run's step exists, its `OK`
/// gives the instance's, and, with the instance's choice, the relation holds after it.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_cseg6_plain(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>,
    kk: nat, y: Option<nat>, tt: Option<nat>, ch: spec_fn(nat) -> u8, ve: Seq<TEv>,
    trs: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, t: int, dk: XDrv)
    requires
        cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes),
        l <= t <= e,
        t < ve.len(),
        t - l < rs.len(),
        cvs(evs, b, nb, l, e, rs)[t] == evs[t],
        t == e ==> !(evs[t] is Expose),
        cinv6(evs, b, nb, l, e, rs, trs, t, dk),
    ensures
        ({
            let r = cnext_st(chk, dk, evs[t], rs[t - l]);
            &&& cstep(chk, dk, evs[t], rs[t - l], r.0, r.1)
            &&& r.0 == WATCHED_OK ==> codes[t] == WATCHED_OK
            &&& r.0 == WATCHED_OK && t + 1 <= kk && cagree_at(ch, chk, evs[t], trs[t]) ==> cinv6(
                evs, b, nb, l, e, rs, trs, t + 1, r.1)
        }),
{
    hide(crel6);
    hide(cctx);
    hide(kexpose);
    hide(cknown);
    hide(cev_pre6);
    hide(cev_post6);
    hide(cev_pre_code6);
    hide(cnext_st);
    hide(cstep);
    let v = cvs(evs, b, nb, l, e, rs);
    let ev = evs[t];
    let rt = rs[t - l];
    let a = tree_run(v.take(t))->Ok_0;
    let dc = trs[t];
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, t);
    lemma_crel6_get(a, dc, dk, 0);
    assert(ve[t] == v[t]);
    assert(xstep(ch, dc, ev, codes[t], trs[t + 1]));
    assert(no_int_ev(evs[t]));
    let r = cnext_st(chk, dk, ev, rt);
    let dr = if rt {
        creset(dk, ev)
    } else {
        dk
    };
    // The exposure's tag is the instance's, and the exposure is feasible.
    if ev is Expose {
        let p = ev->Expose_0;
        assert(ckeep(evs, b, nb, l, e, rs)(t));
        assert(cvisible(evs, nb, l, rs, t));
        let pq = p->Tag_0;
        assert(clive(dk, pq));
        lemma_crel6_get(a, dc, dk, pq);
        assert(cptag(dk, p, rt) == xtag(dc, p));
        lemma_kexpose_feas6(a, dc, dk, xtag(dc, p));
        assert(kexpose(dc.s, xtag(dc, p), true).0);
        assert(xfeasible(dr, ev));
    }
    assert(cstep(chk, dk, ev, rt, r.0, r.1)) by {
        reveal(cstep);
        reveal(cnext_st);
    }
    if ev is Retag && cptag(dk, ev->Retag_0, rt) == WATCHED_UNKNOWN_TAG {
        lemma_cseg6_noe(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, t, dk);
    }
    if r.0 == WATCHED_OK {
        assert(cev_pre_code6(ch, chk, a, dc, dk, ev, rt, codes[t], trs[t + 1], r.0, r.1)) by {
            reveal(cev_pre_code6);
        }
        lemma_csim_code6(ch, chk, a, dc, dk, ev, rt, codes[t], trs[t + 1], r.0, r.1);
        if t + 1 <= kk && cagree_at(ch, chk, ev, dc) {
            assert(cev_pre6(ch, chk, a, dc, dk, ev, rt, codes[t], trs[t + 1], r.0, r.1)) by {
                reveal(cev_pre6);
                reveal(cev_pre_code6);
            }
            lemma_csim_step6(ch, chk, a, dc, dk, ev, rt, codes[t], trs[t + 1], r.0, r.1);
            lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, t + 1);
            let cur = v.take(t + 1);
            assert(cur.drop_last() =~= v.take(t));
            assert(cur.last() == ev);
            assert(tree_run(cur) == tree_step(a, ev));
            assert(crel6(tree_run(cur)->Ok_0, trs[t + 1], r.1)) by {
                reveal(cev_post6);
            }
            lemma_crel6_get(tree_run(cur)->Ok_0, trs[t + 1], r.1, 0);
            assert(forall|q: int| 0 <= q < dk.tags.len() ==> #[trigger] r.1.tags[q] == dk.tags[q])
                by {
                reveal(cev_post6);
            }
            lemma_cknows_step(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, chk, t, dk,
                r.0, r.1);
        }
    }
}

/// An event of the segment, kept by the virtual run or not.
pub proof fn lemma_cseg6_step(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>,
    kk: nat, y: Option<nat>, tt: Option<nat>, ch: spec_fn(nat) -> u8, ve: Seq<TEv>,
    trs: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, t: int, dk: XDrv)
    requires
        cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes),
        l <= t <= e,
        t < ve.len(),
        t - l < rs.len(),
        t == e ==> !(evs[t] is Expose),
        cinv6(evs, b, nb, l, e, rs, trs, t, dk),
    ensures
        ({
            let r = cnext_st(chk, dk, evs[t], rs[t - l]);
            &&& cstep(chk, dk, evs[t], rs[t - l], r.0, r.1)
            &&& r.0 == WATCHED_OK ==> codes[t] == WATCHED_OK
            &&& r.0 == WATCHED_OK && t + 1 <= kk && cagree_at(ch, chk, evs[t], trs[t]) ==> cinv6(
                evs, b, nb, l, e, rs, trs, t + 1, r.1)
        }),
{
    hide(cinv6);
    hide(cvctx);
    let v = cvs(evs, b, nb, l, e, rs);
    assert(v[t] == (if evs[t] is Expose && !ckeep(evs, b, nb, l, e, rs)(t) {
        TEv::EndProt((evs.len() + 1) as nat)
    } else {
        evs[t]
    })) by {
        reveal(cvctx);
    }
    if evs[t] is Expose && !cvisible(evs, nb, l, rs, t) {
        lemma_cseg6_mixed(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, chk, t, dk);
    } else {
        lemma_cseg6_plain(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, chk, t, dk);
    }
}

/// The verdict of the contract run's greedy step `k`.
pub open spec fn cgcode(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, l: int, rs: Seq<bool>, hd: XDrv,
    k: nat) -> u8 {
    cnext_st(chk, crun_st(chk, evs, l, rs, hd, k), evs[l + k], rs[k as int]).0
}

/// The contract run's step `k` exists.
pub open spec fn cgstep(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, l: int, rs: Seq<bool>, hd: XDrv,
    k: nat) -> bool {
    cstep(chk, crun_st(chk, evs, l, rs, hd, k), evs[l + k], rs[k as int], cgcode(chk, evs, l, rs,
        hd, k), crun_st(chk, evs, l, rs, hd, k + 1))
}

/// The contract run over its first `n` steps, when they exist.
pub proof fn lemma_cgtrace(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, l: int, rs: Seq<bool>,
    hd: XDrv, n: nat) -> (r: (Seq<XDrv>, Seq<u8>))
    requires
        0 <= l,
        l + n <= evs.len(),
        n <= rs.len(),
        forall|k: nat| k < n ==> #[trigger] cgstep(chk, evs, l, rs, hd, k),
    ensures
        ctrace_at(chk, evs, l, rs.take(n as int), hd, r.0, r.1),
        forall|k: int| 0 <= k < n ==> #[trigger] r.1[k] == cgcode(chk, evs, l, rs, hd, k as nat),
        r.0[n as int] == crun_st(chk, evs, l, rs, hd, n),
{
    hide(cstep);
    hide(cnext_st);
    let ctr = Seq::new((n + 1) as nat, |k: int| crun_st(chk, evs, l, rs, hd, k as nat));
    let ccodes = Seq::new(n, |k: int| cgcode(chk, evs, l, rs, hd, k as nat));
    let rt = rs.take(n as int);
    assert forall|k: int| 0 <= k < rt.len() implies #[trigger] cstep(chk, ctr[k], evs[l + k],
        rt[k], ccodes[k], ctr[k + 1]) by {
        assert(cgstep(chk, evs, l, rs, hd, k as nat));
        assert(rt[k] == rs[k]);
    }
    (ctr, ccodes)
}

/// The contract run of the segment, `i` events from the head with every verdict `OK`: its steps
/// exist, the instance reports `OK` there too, and the relation holds.
pub proof fn lemma_cseg6_run(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>,
    kk: nat, y: Option<nat>, tt: Option<nat>, ch: spec_fn(nat) -> u8, ve: Seq<TEv>,
    trs: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, hd: XDrv, i: nat)
    requires
        cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes),
        cinv6(evs, b, nb, l, e, rs, trs, l, hd),
        l + i <= e,
        l + i <= ve.len(),
        i <= rs.len(),
        forall|k: nat| k < i ==> #[trigger] cgcode(chk, evs, l, rs, hd, k) == WATCHED_OK,
        forall|k: int| l <= k < l + i ==> cagree_at(ch, chk, evs[k], #[trigger] trs[k]),
    ensures
        forall|k: nat| k < i ==> #[trigger] cgstep(chk, evs, l, rs, hd, k),
        forall|k: int| l <= k < l + i ==> #[trigger] codes[k] == WATCHED_OK,
        cinv6(evs, b, nb, l, e, rs, trs, l + i, crun_st(chk, evs, l, rs, hd, i)),
    decreases i,
{
    hide(cinv6);
    hide(cvctx);
    hide(cgstep);
    hide(cnext_st);
    if i > 0 {
        let i1 = (i - 1) as nat;
        lemma_cseg6_run(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, chk, hd, i1);
        let t = l + i1;
        let dk = crun_st(chk, evs, l, rs, hd, i1);
        assert(e <= kk) by {
            reveal(cvctx);
        }
        assert(cgcode(chk, evs, l, rs, hd, i1) == WATCHED_OK);
        assert(cagree_at(ch, chk, evs[t], trs[t]));
        lemma_cseg6_step(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, chk, t, dk);
        assert(t - l == i1);
        assert(crun_st(chk, evs, l, rs, hd, i) == cnext_st(chk, dk, evs[t], rs[t - l]).1);
        assert(cgstep(chk, evs, l, rs, hd, i1)) by {
            reveal(cgstep);
        }
        assert(l + i == t + 1);
    }
}

/// The contract run of the segment reports at or before the instance's report at `e`.
pub proof fn lemma_cfind6(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>,
    kk: nat, y: Option<nat>, tt: Option<nat>, ch: spec_fn(nat) -> u8, ve: Seq<TEv>,
    trs: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, hd: XDrv, i: nat) -> (q: nat)
    requires
        cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes),
        cinv6(evs, b, nb, l, e, rs, trs, l, hd),
        e < ve.len(),
        rs.len() == e + 1 - l,
        !(evs[e] is Expose),
        codes[e] != WATCHED_OK,
        l + i <= e,
        forall|k: nat| k < i ==> #[trigger] cgcode(chk, evs, l, rs, hd, k) == WATCHED_OK,
        forall|k: int| l <= k < e ==> cagree_at(ch, chk, evs[k], #[trigger] trs[k]),
    ensures
        i <= q <= e - l,
        forall|k: nat| k < q ==> #[trigger] cgcode(chk, evs, l, rs, hd, k) == WATCHED_OK,
        cgcode(chk, evs, l, rs, hd, q) != WATCHED_OK,
        forall|k: nat| k <= q ==> #[trigger] cgstep(chk, evs, l, rs, hd, k),
    decreases e - l - i,
{
    hide(cinv6);
    hide(cvctx);
    hide(cgstep);
    hide(cnext_st);
    assert(e <= kk) by {
        reveal(cvctx);
    }
    lemma_cseg6_run(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, chk, hd, i);
    let t = l + i;
    let dk = crun_st(chk, evs, l, rs, hd, i);
    lemma_cseg6_step(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, chk, t, dk);
    assert(t - l == i);
    assert(crun_st(chk, evs, l, rs, hd, i + 1) == cnext_st(chk, dk, evs[t], rs[t - l]).1);
    assert(cgstep(chk, evs, l, rs, hd, i)) by {
        reveal(cgstep);
    }
    if cgcode(chk, evs, l, rs, hd, i) != WATCHED_OK {
        i
    } else {
        assert(t != e);
        lemma_cfind6(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, chk, hd, i + 1)
    }
}

/// The contract run of the iteration `l..e` reports before `e`, or reaches `e` with every verdict
/// `OK`, related to the instance there.
pub proof fn lemma_cfind6_latch(evs: Seq<TEv>, b: int, nb: nat, l: int, e: int, rs: Seq<bool>,
    kk: nat, y: Option<nat>, tt: Option<nat>, ch: spec_fn(nat) -> u8, ve: Seq<TEv>,
    trs: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, hd: XDrv, i: nat) -> (q: nat)
    requires
        cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes),
        cinv6(evs, b, nb, l, e, rs, trs, l, hd),
        e <= ve.len(),
        rs.len() == e - l,
        l + i <= e,
        forall|k: nat| k < i ==> #[trigger] cgcode(chk, evs, l, rs, hd, k) == WATCHED_OK,
        forall|k: int| l <= k < e ==> cagree_at(ch, chk, evs[k], #[trigger] trs[k]),
    ensures
        i <= q <= e - l,
        forall|k: nat| k < q ==> #[trigger] cgcode(chk, evs, l, rs, hd, k) == WATCHED_OK,
        forall|k: nat| k < q ==> #[trigger] cgstep(chk, evs, l, rs, hd, k),
        q < e - l ==> cgcode(chk, evs, l, rs, hd, q) != WATCHED_OK && cgstep(chk, evs, l, rs, hd,
            q),
        q == e - l ==> cinv6(evs, b, nb, l, e, rs, trs, e, crun_st(chk, evs, l, rs, hd, q)),
    decreases e - l - i,
{
    hide(cinv6);
    hide(cvctx);
    hide(cgstep);
    hide(cnext_st);
    assert(e <= kk) by {
        reveal(cvctx);
    }
    lemma_cseg6_run(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, chk, hd, i);
    if l + i == e {
        i
    } else {
        let t = l + i;
        let dk = crun_st(chk, evs, l, rs, hd, i);
        lemma_cseg6_step(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, chk, t, dk);
        assert(t - l == i);
        assert(crun_st(chk, evs, l, rs, hd, i + 1) == cnext_st(chk, dk, evs[t], rs[t - l]).1);
        assert(cgstep(chk, evs, l, rs, hd, i)) by {
            reveal(cgstep);
        }
        if cgcode(chk, evs, l, rs, hd, i) != WATCHED_OK {
            i
        } else {
            lemma_cfind6_latch(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, chk, hd, i + 1)
        }
    }
}

// =============================================================================================
// The latch
// =============================================================================================

/// The `W` and `T` part of the latch check.
pub open spec fn klatch_wt(s: KState, e: KState, common: u8, writers: u8, may: u8, inits: u8) -> bool {
    &&& klatch_slot(s.w, e.w, common & 1 != 0, writers & 1 != 0, may & 1 != 0, inits & 1 != 0)
    &&& klatch_slot(s.t, e.t, common & 2 != 0, writers & 2 != 0, may & 2 != 0, inits & 2 != 0)
}

/// The latch check of the `k = 0` instance at the end of an iteration is the one of the
/// instance of a segment, with its exposure slots taken from the snapshot: both are the `W` and
/// `T` part.
pub proof fn lemma_klatch_mix(d0b: XDrv, d0l: XDrv, d1b: XDrv, d1l: XDrv, common: u8, writers: u8,
    may: u8, inits: u8)
    requires
        cwt(d0b, d1b),
        cwt(d0l, d1l),
        !d0l.s.lost,
        !d1l.s.lost,
        !d0b.s.e1.chosen && !d0b.s.e2.chosen && !d0b.s.e3.chosen && !d0b.s.e4.chosen,
    ensures
        klatch(d0l.s, d0b.s, common, writers, may, inits) == klatch_wt(d1l.s, d1b.s, common, writers,
            may, inits),
        klatch(kmix(d1b.s, d1l.s), d1b.s, common, writers, may, inits) == klatch_wt(d1l.s, d1b.s,
            common, writers, may, inits),
{
    let x = kmix(d1b.s, d1l.s);
    assert(x.w == d1l.s.w && x.t == d1l.s.t && !x.lost);
    assert(klatch_slot(x.e1, d1b.s.e1, common & 4 != 0, writers & 4 != 0, may & 4 != 0, inits & 4 != 0));
    assert(klatch_slot(x.e2, d1b.s.e2, common & 8 != 0, writers & 8 != 0, may & 8 != 0, inits & 8 != 0));
    assert(klatch_slot(x.e3, d1b.s.e3, common & 16 != 0, writers & 16 != 0, may & 16 != 0, inits & 16 != 0));
    assert(klatch_slot(x.e4, d1b.s.e4, common & 32 != 0, writers & 32 != 0, may & 32 != 0, inits & 32 != 0));
}

/// The contract run's latch check passes only if the instance's `W` and `T` part does.
pub proof fn lemma_clatch6(a: AbsState, dc: XDrv, dk: XDrv, e: KState, common: u8, writers: u8,
    may: u8, inits: u8)
    requires
        crel6(a, dc, dk),
        e.w.chosen ==> kslot(dc.s, 0).chosen && clive(dk, dc.hold[0]),
        e.t.chosen ==> kslot(dc.s, 1).chosen && clive(dk, dc.hold[1]),
        klatch(dk.s, e, common, writers, may, inits),
    ensures
        klatch_wt(dc.s, e, common, writers, may, inits),
{
    hide(ksim);
    hide(klatch_slot);
    lemma_crel6_get(a, dc, dk, 0);
    if e.w.chosen {
        assert(crel_slot(dc, dk, 0));
        lemma_klatch_ksim(dc.s.w, dk.s.w, e.w, common & 1 != 0, writers & 1 != 0, may & 1 != 0, inits & 1 != 0);
    } else {
        reveal(klatch_slot);
    }
    if e.t.chosen {
        assert(crel_slot(dc, dk, 1));
        lemma_klatch_ksim(dc.s.t, dk.s.t, e.t, common & 2 != 0, writers & 2 != 0, may & 2 != 0, inits & 2 != 0);
    } else {
        reveal(klatch_slot);
    }
}

// =============================================================================================
// The `usable` clauses
// =============================================================================================

/// The `W` bit of a code tag: whether `W` is above the tag.
pub open spec fn cwbit(c: u8) -> bool {
    kbelow(c) & 1 != 0
}

/// The `W` bit of a retag's new code tag: the parent's, or the new tag is `W`'s.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cwbit_new(s1: KState, c: u8, g: Retag, chn: u8)
    requires
        c <= 0xCDu8 || c == WATCHED_UNKNOWN_TAG,
        !s1.lost,
        s1.tree_count == 0,
    ensures
        cwbit(cnb_tag(s1, c, g, chn)) == (cwbit(c) || cnb_plan(s1, c, g, chn).pick_w),
{
    let pl = cnb_plan(s1, c, g, chn);
    let t = cnb_tag(s1, c, g, chn);
    if c == WATCHED_UNKNOWN_TAG {
        lemma_cnb_unknown(s1, g, chn);
        assert(kbelow(0xFFu8) == 0u8);
    } else {
        lemma_cnb_known6(s1, c, g, chn);
        lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
        let below = pl.below;
        let picked = pl.picked;
        assert(below == kbelow(c)) by {
            reveal(knb_plan);
        }
        assert(picked == m6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4)
            && pl.anc == below | picked) by {
            reveal(knb_plan);
        }
        assert(below < 64u8) by {
            assert(c & 63u8 < 64u8) by (bit_vector);
        }
        if picked != 0u8 {
            let anc = pl.anc;
            assert(t == 0x40u8 | anc);
            assert(((0x40u8 | (below | picked)) < 0xC0u8) && (((0x40u8 | (below | picked)) & 63u8)
                & 1u8 != 0) == ((below & 1u8 != 0) || (picked & 1u8 != 0))) by (bit_vector)
                requires
                    below < 64u8 && picked < 64u8,
            ;
        } else if pl.is_cell {
            assert(t == kcell_tag(c));
            assert(!pl.pick_w);
            if c >= 0x40u8 && c < 0x80u8 {
                assert(((c + 0x40u8) as u8) & 63u8 == c & 63u8 && ((c + 0x40u8) as u8) < 0xC0u8)
                    by (bit_vector)
                    requires
                        c >= 0x40u8 && c < 0x80u8,
                ;
            } else if c == 0u8 {
                assert(0x80u8 & 63u8 == 0u8 && 0u8 & 63u8 == 0u8) by (bit_vector);
            }
            assert(cwbit(t) == cwbit(c));
        } else if below != 0u8 {
            assert(t == below);
            assert(below & 63u8 == below) by (bit_vector)
                requires
                    below < 64u8,
            ;
            assert(cwbit(t) == cwbit(c));
        } else {
            assert(t >= 0xC0u8);
            assert(cwbit(t) == cwbit(c));
        }
        assert(cwbit(t) == (cwbit(c) || pl.pick_w));
    }
}

/// Two instances whose choices agree on `W` and `T`, one on the run and one on a virtual run:
/// every tag's code has the same `W` bit.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cwbit_run(ch0: spec_fn(nat) -> u8, ch1: spec_fn(nat) -> u8, evs: Seq<TEv>,
    keep: spec_fn(int) -> bool, n: nat, e0: Seq<TEv>, tr0: Seq<XDrv>, codes0: Seq<u8>,
    e1: Seq<TEv>, tr1: Seq<XDrv>, codes1: Seq<u8>, t: nat)
    requires
        no_int(evs),
        n > evs.len(),
        e0.len() <= evs.len(),
        e1.len() <= evs.len(),
        e0 == evs.take(e0.len() as int),
        e1 == cvirt(evs, keep, n).take(e1.len() as int),
        xtrace(ch0, e0, tr0, codes0),
        xtrace(ch1, e1, tr1, codes1),
        cwt_ch(ch0, ch1),
        t <= e0.len(),
        t <= e1.len(),
        tree_ok(evs.take(t as int)),
    ensures
        tr0[t as int].tags.len() == tr1[t as int].tags.len(),
        forall|q: int|
            0 <= q < tr0[t as int].tags.len() ==> #[trigger] cwbit(tr0[t as int].tags[q]) == cwbit(
                tr1[t as int].tags[q]),
    decreases t,
{
    hide(cwt);
    hide(xstep);
    hide(cctx);
    hide(cnb_plan);
    hide(cnb_tag);
    hide(cnb_state);
    hide(cnew);
    hide(kaccess);
    hide(kapply);
    hide(kwrote);
    hide(knb_plan);
    hide(knb_state);
    hide(knb_tag);
    hide(kexpose);
    hide(kend);
    hide(kdealloc);
    let v = cvirt(evs, keep, n);
    lemma_cwt_run(ch0, ch1, evs, keep, n, e0, tr0, codes0, e1, tr1, codes1, t);
    assert(tr0[t as int].tags.len() == tr1[t as int].tags.len()) by {
        reveal(cwt);
    }
    if t == 0 {
        assert(tr0[0].tags == seq![crate::watched_impl::WATCHED_ROOT_TAG] && tr1[0].tags == seq![crate::watched_impl::WATCHED_ROOT_TAG]);
    } else {
        let u = (t - 1) as nat;
        let cur = evs.take(t as int);
        assert(cur.drop_last() =~= evs.take(u as int));
        lemma_tree_prefix(cur);
        lemma_cwbit_run(ch0, ch1, evs, keep, n, e0, tr0, codes0, e1, tr1, codes1, u);
        lemma_cwt_run(ch0, ch1, evs, keep, n, e0, tr0, codes0, e1, tr1, codes1, u);
        lemma_tsim_run(evs, keep, n, u as int);
        assert(e0.take(u as int) =~= evs.take(u as int));
        assert(e1.take(u as int) =~= v.take(u as int));
        lemma_no_int_take(evs, e0.len() as int);
        lemma_cvirt_no_int(evs, keep, n);
        lemma_no_int_take(v, e1.len() as int);
        let a0 = tree_run(evs.take(u as int))->Ok_0;
        let a1 = tree_run(v.take(u as int))->Ok_0;
        lemma_cctx_run(ch0, e0, tr0, codes0, u);
        lemma_cctx_run(ch1, e1, tr1, codes1, u);
        lemma_nolost_run(ch0, e0, tr0, codes0, u);
        lemma_nolost_run(ch1, e1, tr1, codes1, u);
        let d0 = tr0[u as int];
        let d1 = tr1[u as int];
        let ev0 = evs[u as int];
        let ev1 = v[u as int];
        assert(e0[u as int] == ev0 && e1[u as int] == ev1);
        assert(xstep(ch0, tr0[u as int], e0[u as int], codes0[u as int], tr0[u + 1 as int]));
        assert(xstep(ch1, tr1[u as int], e1[u as int], codes1[u as int], tr1[u + 1 as int]));
        assert(u + 1 == t);
        assert(no_int_ev(ev0));
        assert(d0.tags.len() == d1.tags.len() && d1.s.w.chosen == d0.s.w.chosen) by {
            reveal(cwt);
        }
        if ev0 is Retag {
            let p = ev0->Retag_0;
            let g = ev0->Retag_1;
            assert(ev1 == ev0);
            let nn = d0.tags.len() as nat;
            lemma_xstep_adds(ch0, d0, p, g, codes0[u as int], tr0[t as int]);
            lemma_xstep_adds(ch1, d1, p, g, codes1[u as int], tr1[t as int]);
            lemma_xstep_retag(ch0, d0, p, g, codes0[u as int], tr0[t as int]);
            lemma_xstep_retag(ch1, d1, p, g, codes1[u as int], tr1[t as int]);
            let c0 = xtag(d0, p);
            let c1 = xtag(d1, p);
            lemma_xtag_known(a0, d0, p);
            lemma_xtag_known(a1, d1, p);
            let s10 = cread(d0.s, c0, g).1;
            let s11 = cread(d1.s, c1, g).1;
            lemma_cnew_parts(ch0(nn), d0, c0, p, g, s10);
            lemma_cnew_parts(ch1(nn), d1, c1, p, g, s11);
            if xadds(d0, p, g) {
                let pq = p->Tag_0;
                assert(p is Tag && pq < nn);
                lemma_cctx_get(a0, d0);
                lemma_cctx_get(a1, d1);
                lemma_ccode_known(a0, d0, pq);
                lemma_ccode_known(a1, d1, pq);
                assert(cwbit(c0) == cwbit(c1));
                lemma_tc0(a0, d0);
                lemma_tc0(a1, d1);
                assert(!s10.lost && s10.tree_count == 0 && s10.w.chosen == d0.s.w.chosen) by {
                    if g.covers && !new_is_cell(g) {
                        lemma_kaccess_keep(d0.s, c0, false, 0);
                    }
                }
                assert(!s11.lost && s11.tree_count == 0 && s11.w.chosen == d1.s.w.chosen) by {
                    if g.covers && !new_is_cell(g) {
                        lemma_kaccess_keep(d1.s, c1, false, 0);
                    }
                }
                lemma_cnb_known6(s10, c0, g, ch0(nn));
                lemma_cnb_known6(s11, c1, g, ch1(nn));
                assert((ch0(nn) == 0u8) == (ch1(nn) == 0u8));
                assert(cnb_plan(s10, c0, g, ch0(nn)).is_cell == cnb_plan(s11, c1, g, ch1(nn)).is_cell);
                lemma_cwbit_new(s10, c0, g, ch0(nn));
                lemma_cwbit_new(s11, c1, g, ch1(nn));
                assert(cwbit(tr0[t as int].tags[nn as int]) == cwbit(tr1[t as int].tags[nn as int]));
            }
            assert forall|q: int| 0 <= q < tr0[t as int].tags.len() implies #[trigger] cwbit(
                tr0[t as int].tags[q]) == cwbit(tr1[t as int].tags[q]) by {
                if q < nn {
                    assert(tr0[t as int].tags[q] == d0.tags[q]);
                    assert(tr1[t as int].tags[q] == d1.tags[q]);
                }
            }
        } else {
            assert(!(ev1 is Retag));
            assert(tr0[t as int].tags == d0.tags) by {
                reveal(xstep);
            }
            assert(tr1[t as int].tags == d1.tags) by {
                reveal(xstep);
            }
        }
    }
}

/// The `usable` clauses `us` of a loop (`Action::LoopUsable`): each a tag older than the loop,
/// given by its index, through which code after the loop accesses memory (a write if the flag
/// is set), which the loop does not reassign. They pass in `s` for the snapshot `e`, whose codes
/// are `tags`.
pub open spec fn kusable_ok(s: KState, e: KState, tags: Seq<u8>, us: Seq<(nat, bool)>) -> bool {
    forall|i: int|
        0 <= i < us.len() ==> #[trigger] kusable(s, e, tags[us[i].0 as int], us[i].1) == WATCHED_OK
}

/// The latch check with the `usable` clauses.
pub open spec fn klatch_u(s: KState, e: KState, tags: Seq<u8>, us: Seq<(nat, bool)>, common: u8,
    writers: u8, may: u8, inits: u8) -> bool {
    klatch(s, e, common, writers, may, inits) && kusable_ok(s, e, tags, us)
}

/// `W`'s local check on two slots with the same bits.
pub proof fn lemma_check_wtp(x: WatchedSlot, y: WatchedSlot, wr: bool)
    requires
        wtp(x, y),
    ensures
        check_fn(x, true, false, wr) == check_fn(y, true, false, wr),
{
}

/// `W`'s local check on a slot and on one that stands for it.
pub proof fn lemma_check_ksim(x: WatchedSlot, y: WatchedSlot, wr: bool)
    requires
        ksim(x, y),
    ensures
        check_fn(x, true, false, wr) == check_fn(y, true, false, wr),
{
}

/// The `usable` clauses of two instances with the same `W` and the same `W` bits of codes.
pub proof fn lemma_kusable_wt(d0b: XDrv, d0l: XDrv, d1b: XDrv, d1l: XDrv, us: Seq<(nat, bool)>)
    requires
        cwt(d0b, d1b),
        cwt(d0l, d1l),
        d0l.s.tree_count == 0 && d1l.s.tree_count == 0,
        forall|i: int| 0 <= i < us.len() ==> (#[trigger] us[i]).0 < d0b.tags.len(),
        forall|q: int| 0 <= q < d0b.tags.len() ==> #[trigger] cwbit(d0b.tags[q]) == cwbit(d1b.tags[q]),
        forall|q: int| 0 <= q < d0b.tags.len() ==> #[trigger] d0b.tags[q] <= 0xCDu8,
        forall|q: int| 0 <= q < d1b.tags.len() ==> #[trigger] d1b.tags[q] <= 0xCDu8,
    ensures
        kusable_ok(d0l.s, d0b.s, d0b.tags, us) == kusable_ok(d1l.s, d1b.s, d1b.tags, us),
{
    assert forall|i: int| 0 <= i < us.len() implies kusable(d0l.s, d0b.s, d0b.tags[us[i].0 as int],
        us[i].1) == kusable(d1l.s, d1b.s, d1b.tags[us[i].0 as int], us[i].1) by {
        let q = us[i].0 as int;
        let wr = us[i].1;
        assert(cwbit(d0b.tags[q]) == cwbit(d1b.tags[q]));
        lemma_check_wtp(d0b.s.w, d1b.s.w, wr);
        lemma_check_wtp(d0l.s.w, d1l.s.w, wr);
    }
    if kusable_ok(d0l.s, d0b.s, d0b.tags, us) {
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] kusable(d1l.s, d1b.s, d1b.tags[
            us[i].0 as int], us[i].1) == WATCHED_OK by {
            assert(kusable(d0l.s, d0b.s, d0b.tags[us[i].0 as int], us[i].1) == WATCHED_OK);
        }
    }
    if kusable_ok(d1l.s, d1b.s, d1b.tags, us) {
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] kusable(d0l.s, d0b.s, d0b.tags[
            us[i].0 as int], us[i].1) == WATCHED_OK by {
            assert(kusable(d1l.s, d1b.s, d1b.tags[us[i].0 as int], us[i].1) == WATCHED_OK);
        }
    }
}

/// At the head: the `usable` clauses hold in the head state when they hold in the state it
/// stands for.
pub proof fn lemma_kusable_head(e: KState, x: KState, h: KState, tags: Seq<u8>,
    us: Seq<(nat, bool)>)
    requires
        e.w.chosen ==> ksim(x.w, h.w),
        h.tree_count == x.tree_count,
    ensures
        kusable_ok(h, e, tags, us) == kusable_ok(x, e, tags, us),
{
    assert forall|i: int| 0 <= i < us.len() implies kusable(h, e, tags[us[i].0 as int], us[i].1)
        == kusable(x, e, tags[us[i].0 as int], us[i].1) by {
        if e.w.chosen {
            lemma_check_ksim(x.w, h.w, us[i].1);
        }
    }
    if kusable_ok(h, e, tags, us) {
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] kusable(x, e, tags[us[i].0 as int],
            us[i].1) == WATCHED_OK by {
            assert(kusable(h, e, tags[us[i].0 as int], us[i].1) == WATCHED_OK);
        }
    }
    if kusable_ok(x, e, tags, us) {
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] kusable(h, e, tags[us[i].0 as int],
            us[i].1) == WATCHED_OK by {
            assert(kusable(x, e, tags[us[i].0 as int], us[i].1) == WATCHED_OK);
        }
    }
}

/// At the latch: the contract run's `usable` clauses pass only if the instance's do.
pub proof fn lemma_kusable_crel(a: AbsState, dc: XDrv, dk: XDrv, e: KState, tags: Seq<u8>,
    us: Seq<(nat, bool)>)
    requires
        crel6(a, dc, dk),
        e.w.chosen ==> kslot(dc.s, 0).chosen && clive(dk, dc.hold[0]),
    ensures
        kusable_ok(dk.s, e, tags, us) == kusable_ok(dc.s, e, tags, us),
{
    lemma_crel6_get(a, dc, dk, 0);
    assert forall|i: int| 0 <= i < us.len() implies kusable(dk.s, e, tags[us[i].0 as int], us[i].1)
        == kusable(dc.s, e, tags[us[i].0 as int], us[i].1) by {
        if e.w.chosen {
            assert(crel_slot(dc, dk, 0));
            lemma_check_ksim(dc.s.w, dk.s.w, us[i].1);
        }
    }
    if kusable_ok(dk.s, e, tags, us) {
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] kusable(dc.s, e, tags[
            us[i].0 as int], us[i].1) == WATCHED_OK by {
            assert(kusable(dk.s, e, tags[us[i].0 as int], us[i].1) == WATCHED_OK);
        }
    }
    if kusable_ok(dc.s, e, tags, us) {
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] kusable(dk.s, e, tags[
            us[i].0 as int], us[i].1) == WATCHED_OK by {
            assert(kusable(dc.s, e, tags[us[i].0 as int], us[i].1) == WATCHED_OK);
        }
    }
}

/// The snapshot passes its own `usable` clauses.
pub proof fn lemma_kusable_refl(e: KState, tags: Seq<u8>, us: Seq<(nat, bool)>)
    ensures
        kusable_ok(e, e, tags, us),
{
}

// =============================================================================================
// Theorem 23
// =============================================================================================

/// A path of Kani's contract check of the iteration from the head `l` (entry `b`), for the
/// resets `rs` of its events: the code's run of the events before the loop from `d0`, with every
/// verdict `OK` (choices `chp`); a state `watched_loop_head` produces from that run's state at
/// `b` (choices `x`) that satisfies the loop's `usable` clauses `us`, with the tags older than
/// the loop known and the others unknown; and a contract run from it (choices `chk`) over the
/// events `l..l + n` with the first `n` resets, with every verdict `OK` but its last, which is
/// not; or, when `latch`, that reaches `l + rs.len()` with every verdict `OK` and fails the latch
/// check or a `usable` clause there.
pub open spec fn cpath6(evs: Seq<TEv>, d0: XDrv, b: nat, l: nat, rs: Seq<bool>, latch: bool,
    us: Seq<(nat, bool)>, common: u8, writers: u8, may: u8, inits: u8, chp: spec_fn(nat) -> u8,
    trp: Seq<XDrv>, codesp: Seq<u8>,
    x: KState, hd: XDrv, chk: spec_fn(nat) -> u8, n: nat, ctr: Seq<XDrv>, ccodes: Seq<u8>) -> bool {
    let dp = trp[b as int];
    &&& xtrace(chp, evs.take(b as int), trp, codesp)
    &&& trp[0] == d0
    &&& forall|q: int| 0 <= q < b ==> #[trigger] codesp[q] == WATCHED_OK
    &&& hd.s == khv(dp.s, x, common, writers, may, inits)
    &&& kusable_ok(hd.s, dp.s, dp.tags, us)
    &&& hd.tags.len() == tree_run(evs.take(l as int))->Ok_0.count
    &&& forall|q: int|
        0 <= q < hd.tags.len() ==> #[trigger] hd.tags[q] == (if q < dp.tags.len() {
            dp.tags[q]
        } else {
            WATCHED_UNKNOWN_TAG
        })
    &&& n <= rs.len()
    &&& ctrace_at(chk, evs, l as int, rs.take(n as int), hd, ctr, ccodes)
    &&& forall|q: int| 0 <= q < n - 1 ==> #[trigger] ccodes[q] == WATCHED_OK
    &&& (n > 0 && ccodes[n - 1] != WATCHED_OK) || (latch && n == rs.len() && (n == 0
        || ccodes[n - 1] == WATCHED_OK) && !klatch_u(ctr[n as int].s, dp.s, dp.tags, us, common,
        writers, may, inits))
}

/// Some path of the contract check of the iteration from `l` reports, for the resets `rs`.
pub open spec fn ccheck6(evs: Seq<TEv>, d0: XDrv, b: nat, l: nat, rs: Seq<bool>, latch: bool,
    us: Seq<(nat, bool)>, common: u8, writers: u8, may: u8, inits: u8) -> bool {
    exists|chp: spec_fn(nat) -> u8, trp: Seq<XDrv>, codesp: Seq<u8>, x: KState, hd: XDrv,
        chk: spec_fn(nat) -> u8, n: nat, ctr: Seq<XDrv>, ccodes: Seq<u8>|
        #[trigger] cpath6(evs, d0, b, l, rs, latch, us, common, writers, may, inits, chp, trp, codesp, x,
            hd, chk, n, ctr, ccodes)
}

/// The check of the iteration from the head `ls[i]`, which contains event `m`, reports at or
/// before `m`, whatever pointers the iteration resets.
pub open spec fn cseg_caught6(evs: Seq<TEv>, d0: XDrv, ls: Seq<nat>, us: Seq<(nat, bool)>, i: int,
    m: nat, common: u8, writers: u8, may: u8, inits: u8) -> bool {
    &&& 0 <= i < ls.len()
    &&& ls[i] <= m < evs.len()
    &&& i + 1 == ls.len() || m < ls[i + 1]
    &&& forall|rs: Seq<bool>|
        rs.len() == m + 1 - ls[i] ==> #[trigger] ccheck6(evs, d0, ls[0], ls[i], rs, false, us,
            common, writers, may, inits)
}

/// The check of the iteration from the head `ls[j - 1]` reports in it or fails the latch check at
/// its end `ls[j]`, whatever pointers it resets.
pub open spec fn citer_caught6(evs: Seq<TEv>, d0: XDrv, ls: Seq<nat>, us: Seq<(nat, bool)>, j: int,
    common: u8, writers: u8, may: u8, inits: u8) -> bool {
    &&& 0 < j < ls.len()
    &&& forall|rs: Seq<bool>|
        rs.len() == ls[j] - ls[j - 1] ==> #[trigger] ccheck6(evs, d0, ls[0], ls[j - 1], rs, true,
            us, common, writers, may, inits)
}

/// Kani's contract check of the loop reports: before the loop, the code's run from `d0` reports
/// at an event `m` (the check runs those events unchanged); or, for some event `m` in the
/// iteration from a head `ls[i]`, whatever pointers the iteration resets, some path of the
/// iteration's check reports at or before `m`; or, for some iteration, whatever pointers it
/// resets, some path of its check reports in it or fails the latch check at its end.
pub open spec fn ccaught6(evs: Seq<TEv>, d0: XDrv, ls: Seq<nat>, us: Seq<(nat, bool)>, common: u8,
    writers: u8, may: u8, inits: u8) -> bool {
    ||| exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
        #[trigger] xreport(ch, evs, tr, codes, m, d0) && m < ls[0]
    ||| exists|i: int, m: nat| #[trigger] cseg_caught6(evs, d0, ls, us, i, m, common, writers, may, inits)
    ||| exists|j: int| #[trigger] citer_caught6(evs, d0, ls, us, j, common, writers, may, inits)
}

/// The setting of a segment's check: the instance, its run before the loop, the head and its
/// relation to the instance, and the facts of `cpath6` on the run before the loop and the head.
pub open spec fn cseg_ready(evs: Seq<TEv>, d0: XDrv, b: int, nb: nat, l: int, e: int,
    rs: Seq<bool>, kk: nat, y: Option<nat>, tt: Option<nat>, ch: spec_fn(nat) -> u8, ve: Seq<TEv>,
    trs: Seq<XDrv>, codes: Seq<u8>, us: Seq<(nat, bool)>, common: u8, writers: u8, may: u8, inits: u8)
    -> bool {
    let hd = chead6(trs[b], trs[l], common, writers, may, inits);
    let trp = trs.take(b + 1);
    let dp = trp[b];
    &&& cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes)
    &&& l <= ve.len()
    &&& trs[0] == d0
    &&& cinv6(evs, b, nb, l, e, rs, trs, l, hd)
    &&& xtrace(ch, evs.take(b), trp, codes.take(b))
    &&& trp[0] == d0
    &&& forall|q: int| 0 <= q < b ==> #[trigger] codes.take(b)[q] == WATCHED_OK
    &&& hd.s == khv(dp.s, kmix(trs[b].s, trs[l].s), common, writers, may, inits)
    &&& kusable_ok(hd.s, dp.s, dp.tags, us)
    &&& hd.tags.len() == tree_run(evs.take(l))->Ok_0.count
    &&& forall|q: int|
        0 <= q < hd.tags.len() ==> #[trigger] hd.tags[q] == (if q < dp.tags.len() {
            dp.tags[q]
        } else {
            WATCHED_UNKNOWN_TAG
        })
}

/// The run before the loop and the head of a segment's check.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cseg_ready(evs: Seq<TEv>, d0: XDrv, b: int, nb: nat, l: int, e: int,
    rs: Seq<bool>, kk: nat, y: Option<nat>, tt: Option<nat>, ch: spec_fn(nat) -> u8, ve: Seq<TEv>,
    trs: Seq<XDrv>, codes: Seq<u8>, us: Seq<(nat, bool)>, common: u8, writers: u8, may: u8, inits: u8)
    requires
        cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes),
        a5_frames(evs),
        l <= ve.len(),
        trs[0] == d0,
        forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK,
        cl2(evs, b as nat, l as nat),
        cl4(evs, b as nat, l as nat),
        klatch(kmix(trs[b].s, trs[l].s), trs[b].s, common, writers, may, inits),
        kusable_ok(trs[l].s, trs[b].s, trs[b].tags, us),
    ensures
        cseg_ready(evs, d0, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, us, common, writers,
            may, inits),
{
    hide(cvctx);
    hide(cinv6);
    hide(chead6);
    hide(xtrace);
    let v = cvs(evs, b, nb, l, e, rs);
    let hd = chead6(trs[b], trs[l], common, writers, may, inits);
    lemma_chead6(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, common, writers, may, inits);
    assert(cinv6(evs, b, nb, l, e, rs, trs, l, hd)) by {
        reveal(cinv6);
    }
    reveal(cvctx);
    assert(codes.len() == ve.len() && trs.len() == ve.len() + 1) by {
        reveal(xtrace);
    }
    // The head satisfies the `usable` clauses, as the instance at the head does.
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, b);
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, l);
    lemma_cctx_get(tree_run(v.take(b))->Ok_0, trs[b]);
    lemma_xhold_run6(ch, ve, trs, codes, b as nat, l as nat, 0);
    assert(trs[b].s.w.chosen ==> kslot(trs[l].s, 0).chosen && clive(hd, trs[l].hold[0])) by {
        if trs[b].s.w.chosen {
            reveal(chead6);
            assert(kslot(trs[b].s, 0).chosen);
            assert(trs[l].hold[0] < nb);
            assert(cknows(evs, nb, l, rs, l, hd));
        }
    }
    reveal(cinv6);
    lemma_kusable_crel(tree_run(v.take(l))->Ok_0, trs[l], hd, trs[b].s, trs[b].tags, us);
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, l);
    let trp = trs.take(b + 1);
    lemma_xtrace_take(ch, ve, trs, codes, b as nat);
    assert(ve.take(b) =~= evs.take(b)) by {
        assert forall|t: int| 0 <= t < b implies #[trigger] ve.take(b)[t] == evs.take(b)[t] by {
            assert(ve[t] == v[t]);
        }
    }
    assert(trp[0] == trs[0]) by {
        reveal(xtrace);
    }
    assert forall|q: int| 0 <= q < b implies #[trigger] codes.take(b)[q] == WATCHED_OK by {
        assert(codes.take(b)[q] == codes[q]);
    }
    reveal(chead6);
    assert(trp[b] == trs[b]);
    assert forall|q: int| 0 <= q < hd.tags.len() implies #[trigger] hd.tags[q] == (if q
        < trs[b].tags.len() {
        trs[b].tags[q]
    } else {
        WATCHED_UNKNOWN_TAG
    }) by {
        if q < trs[b].tags.len() {
            lemma_xtags_run(ch, ve, trs, codes, b as nat, l as nat, q as nat);
        }
    }
}

/// The hypotheses of the loop for the segment from `ls[i]`.
pub proof fn lemma_cloop_seg(evs: Seq<TEv>, ls: Seq<nat>, i: int)
    requires
        cloop(evs, ls),
        0 <= i < ls.len(),
    ensures
        ls[0] <= ls[i] <= ls[ls.len() - 1] <= evs.len(),
        cl2(evs, ls[0], ls[i]),
        cl4(evs, ls[0], ls[i]),
{
    let last = ls.len() - 1;
    if i > 0 {
        assert(ls[0] < ls[i]);
        assert(cl4(evs, ls[0], ls[i]));
    }
    if i < last {
        assert(ls[i] < ls[last]);
    }
}

/// The instance of the `k = 0` run passes the latch check at the head `ls[i]` of its segment
/// (by hypothesis, or as the entry), and so does the segment's instance.
pub proof fn lemma_chead_latch(evs: Seq<TEv>, d0: XDrv, y: Option<nat>, tt: Option<nat>,
    tr0: Seq<XDrv>, codes0: Seq<u8>, m: nat, trs: Seq<XDrv>, ve: Seq<TEv>, ch: spec_fn(nat) -> u8,
    codes: Seq<u8>, b: nat, l: nat, common: u8, writers: u8, may: u8, inits: u8)
    requires
        no_int(evs),
        tree_ok(evs.take(l as int)),
        b <= l <= m,
        l <= ve.len(),
        xreport(xch(y, tt, xsl(evs, (evs.len() - 1) as nat, d0.s.exposed_values, y, tt, 0u8)),
            evs, tr0, codes0, m, cd00(d0)),
        xtrace(ch, ve, trs, codes),
        no_int(ve),
        tree_ok(ve.take(l as int)),
        cwt(tr0[b as int], trs[b as int]),
        cwt(tr0[l as int], trs[l as int]),
        klatch(tr0[l as int].s, tr0[b as int].s, common, writers, may, inits),
    ensures
        klatch(kmix(trs[b as int].s, trs[l as int].s), trs[b as int].s, common, writers, may, inits),
{
    let e0 = evs.take(m as int + 1);
    let ch0 = xch(y, tt, xsl(evs, (evs.len() - 1) as nat, d0.s.exposed_values, y, tt, 0u8));
    assert(e0.take(l as int) =~= evs.take(l as int));
    assert(e0.take(b as int) =~= evs.take(b as int));
    lemma_tree_take_ok(evs, b as int, l as int);
    lemma_no_int_take(evs, m as int + 1);
    lemma_ck0_run(ch0, e0, tr0, codes0, b);
    lemma_nolost_run(ch0, e0, tr0, codes0, l);
    lemma_nolost_run(ch, ve, trs, codes, l);
    assert(!kslot(tr0[b as int].s, 2).chosen && !kslot(tr0[b as int].s, 3).chosen && !kslot(
        tr0[b as int].s, 4).chosen && !kslot(tr0[b as int].s, 5).chosen);
    lemma_klatch_mix(tr0[b as int], tr0[l as int], trs[b as int], trs[l as int], common, writers,
        may, inits);
}

/// The `usable` clauses of the `k = 0` instance and of a segment's instance agree.
pub proof fn lemma_cusable_mix(evs: Seq<TEv>, d0: XDrv, y: Option<nat>, tt: Option<nat>,
    tr0: Seq<XDrv>, codes0: Seq<u8>, m: nat, trs: Seq<XDrv>, ve: Seq<TEv>, ch: spec_fn(nat) -> u8,
    codes: Seq<u8>, b: nat, l: nat, us: Seq<(nat, bool)>)
    requires
        no_int(evs),
        tree_ok(evs.take(l as int)),
        b <= l <= m,
        l <= ve.len(),
        xreport(xch(y, tt, xsl(evs, (evs.len() - 1) as nat, d0.s.exposed_values, y, tt, 0u8)),
            evs, tr0, codes0, m, cd00(d0)),
        xtrace(ch, ve, trs, codes),
        no_int(ve),
        tree_ok(ve.take(l as int)),
        cwt(tr0[b as int], trs[b as int]),
        cwt(tr0[l as int], trs[l as int]),
        cwbits(tr0[b as int], trs[b as int]),
        forall|i: int| 0 <= i < us.len() ==> (#[trigger] us[i]).0 < tree_run(evs.take(
            b as int))->Ok_0.count,
    ensures
        kusable_ok(tr0[l as int].s, tr0[b as int].s, tr0[b as int].tags, us) == kusable_ok(
            trs[l as int].s, trs[b as int].s, trs[b as int].tags, us),
{
    hide(cctx);
    let e0 = evs.take(m as int + 1);
    let ch0 = xch(y, tt, xsl(evs, (evs.len() - 1) as nat, d0.s.exposed_values, y, tt, 0u8));
    assert(e0.take(l as int) =~= evs.take(l as int));
    assert(e0.take(b as int) =~= evs.take(b as int));
    assert(ve.take(b as int) =~= ve.take(l as int).take(b as int));
    lemma_tree_take_ok(evs, b as int, l as int);
    lemma_tree_take_ok(ve, b as int, l as int);
    lemma_no_int_take(evs, m as int + 1);
    lemma_cctx_run(ch0, e0, tr0, codes0, b);
    lemma_cctx_run(ch, ve, trs, codes, b);
    lemma_nolost_run(ch0, e0, tr0, codes0, l);
    lemma_nolost_run(ch, ve, trs, codes, l);
    let a0 = tree_run(evs.take(b as int))->Ok_0;
    let a1 = tree_run(ve.take(b as int))->Ok_0;
    lemma_cctx_get(a0, tr0[b as int]);
    lemma_cctx_get(a1, trs[b as int]);
    assert forall|q: int| 0 <= q < tr0[b as int].tags.len() implies #[trigger] tr0[b as int].tags[q]
        <= 0xCDu8 by {
        lemma_ccode_known(a0, tr0[b as int], q as nat);
    }
    assert forall|q: int| 0 <= q < trs[b as int].tags.len() implies #[trigger] trs[b as int].tags[q]
        <= 0xCDu8 by {
        lemma_ccode_known(a1, trs[b as int], q as nat);
    }
    assert forall|i: int| 0 <= i < us.len() implies (#[trigger] us[i]).0 < tr0[b as int].tags.len()
        by {}
    lemma_kusable_wt(tr0[b as int], tr0[l as int], trs[b as int], trs[l as int], us);
}

/// The setting of a segment's check, from the `k = 0` instance: the segment's instance over its
/// virtual run up to `i`, the run before the loop, and the head.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_cseg_build(evs: Seq<TEv>, d0: XDrv, ls: Seq<nat>, y: Option<nat>,
    tt: Option<nat>, tp: nat, tr0: Seq<XDrv>, codes0: Seq<u8>, m: nat, h: int, e: int,
    rs: Seq<bool>, i: nat, us: Seq<(nat, bool)>, common: u8, writers: u8, may: u8, inits: u8) -> (r: (
    Seq<XDrv>,
    Seq<u8>,
))
    requires
        xinit(d0),
        no_int(evs),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        cloop(evs, ls),
        xsel_ok(evs, (evs.len() - 1) as nat, y, tt, tp),
        xreport(xch(y, tt, xsl(evs, (evs.len() - 1) as nat, d0.s.exposed_values, y, tt, 0u8)),
            evs, tr0, codes0, m, cd00(d0)),
        0 <= h < ls.len(),
        ls[h] <= e <= m,
        e - ls[h] <= rs.len(),
        e <= i <= m + 1,
        klatch_u(tr0[ls[h] as int].s, tr0[ls[0] as int].s, tr0[ls[0] as int].tags, us, common,
            writers, may, inits),
        forall|q: int| 0 <= q < us.len() ==> (#[trigger] us[q]).0 < tree_run(evs.take(
            ls[0] as int))->Ok_0.count,
    ensures
        ({
            let kk = (evs.len() - 1) as nat;
            let b = ls[0] as int;
            let l = ls[h] as int;
            let nb = tree_run(evs.take(b))->Ok_0.count;
            let v = cvs(evs, b, nb, l, e, rs);
            let ch = xch(y, tt, xsl(v, kk, d0.s.exposed_values, y, tt, d0.s.expose_slots));
            &&& cseg_ready(evs, d0, b, nb, l, e, rs, kk, y, tt, ch, v.take(i as int), r.0, r.1,
                us, common, writers, may, inits)
            &&& forall|q: int| 0 <= q < i && q < m ==> #[trigger] r.1[q] == WATCHED_OK
            &&& i == m + 1 ==> r.1[m as int] != WATCHED_OK
            &&& forall|t: int| 0 <= t <= i && t <= kk ==> #[trigger] cwt(tr0[t], r.0[t])
            &&& forall|t: int| 0 <= t <= i && t <= kk ==> #[trigger] cwbits(tr0[t], r.0[t])
        }),
{
    hide(cvctx);
    hide(cseg_ready);
    hide(xreport);
    let kk = (evs.len() - 1) as nat;
    let b = ls[0] as int;
    let l = ls[h] as int;
    lemma_cloop_seg(evs, ls, h);
    assert(m < evs.len()) by {
        reveal(xreport);
    }
    assert(evs.drop_last() =~= evs.take(kk as int));
    lemma_tree_take_ok(evs, b, kk as int);
    let nb = tree_run(evs.take(b))->Ok_0.count;
    let r = lemma_kinst6(evs, b, nb, l, e, rs, d0, y, tt, tp, tr0, codes0, m, i);
    let (trs, codes) = r;
    let v = cvs(evs, b, nb, l, e, rs);
    let ch = xch(y, tt, xsl(v, kk, d0.s.exposed_values, y, tt, d0.s.expose_slots));
    let ve = v.take(i as int);
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, l);
    assert(xtrace(ch, ve, trs, codes)) by {
        reveal(cvctx);
    }
    assert(cwt(tr0[b], trs[b]) && cwt(tr0[l], trs[l]) && cwbits(tr0[b], trs[b]));
    lemma_chead_latch(evs, d0, y, tt, tr0, codes0, m, trs, ve, ch, codes, b as nat, l as nat,
        common, writers, may, inits);
    lemma_cusable_mix(evs, d0, y, tt, tr0, codes0, m, trs, ve, ch, codes, b as nat, l as nat, us);
    lemma_cseg_ready(evs, d0, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, us, common, writers,
        may, inits);
    r
}

/// Case (B) of theorem 23: the check of the iteration that contains the report `m` reports at
/// or before `m`, for any resets.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_ccase6_report(evs: Seq<TEv>, d0: XDrv, ls: Seq<nat>, y: Option<nat>,
    tt: Option<nat>, tp: nat, tr0: Seq<XDrv>, codes0: Seq<u8>, m: nat, h: int, rs: Seq<bool>,
    us: Seq<(nat, bool)>, common: u8, writers: u8, may: u8, inits: u8)
    requires
        xinit(d0),
        no_int(evs),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        cloop(evs, ls),
        xsel_ok(evs, (evs.len() - 1) as nat, y, tt, tp),
        xreport(xch(y, tt, xsl(evs, (evs.len() - 1) as nat, d0.s.exposed_values, y, tt, 0u8)),
            evs, tr0, codes0, m, cd00(d0)),
        0 <= h < ls.len(),
        ls[h] <= m,
        klatch_u(tr0[ls[h] as int].s, tr0[ls[0] as int].s, tr0[ls[0] as int].tags, us, common,
            writers, may, inits),
        forall|q: int| 0 <= q < us.len() ==> (#[trigger] us[q]).0 < tree_run(evs.take(
            ls[0] as int))->Ok_0.count,
        rs.len() == m + 1 - ls[h],
    ensures
        ccheck6(evs, d0, ls[0], ls[h], rs, false, us, common, writers, may, inits),
{
    hide(cvctx);
    hide(cinv6);
    hide(cseg_ready);
    hide(xtrace);
    hide(xreport);
    hide(cpath6);
    hide(chead6);
    hide(cgstep);
    hide(cgcode);
    let kk = (evs.len() - 1) as nat;
    let b = ls[0] as int;
    let l = ls[h] as int;
    let e = m as int;
    assert(m < evs.len()) by {
        reveal(xreport);
    }
    let (trs, codes) = lemma_cseg_build(evs, d0, ls, y, tt, tp, tr0, codes0, m, h, e, rs, m + 1,
        us, common, writers, may, inits);
    let nb = tree_run(evs.take(b))->Ok_0.count;
    let v = cvs(evs, b, nb, l, e, rs);
    let ch = xch(y, tt, xsl(v, kk, d0.s.exposed_values, y, tt, d0.s.expose_slots));
    let ve = v.take(m as int + 1);
    assert(cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes)) by {
        reveal(cseg_ready);
    }
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, e);
    assert(xtrace(ch, ve, trs, codes)) by {
        reveal(cvctx);
    }
    // The contract run's choices.
    let chk = cchk(ch, trs[e]);
    lemma_cagree6(ch, ve, trs, codes, l as nat, m);
    assert forall|k: int| l <= k < e implies cagree_at(ch, chk, evs[k], #[trigger] trs[k]) by {
        assert(ve[k] == v[k]);
        if evs[k] is Retag {
            assert(v[k] == evs[k]);
        }
    }
    // The report is at no exposure.
    assert(!(evs[e] is Expose)) by {
        reveal(xreport);
        reveal(xtrace);
        let ch0 = xch(y, tt, xsl(evs, kk, d0.s.exposed_values, y, tt, 0u8));
        assert(xstep(ch0, tr0[e], evs.take(m as int + 1)[e], codes0[e], tr0[e + 1]));
        assert(evs.take(m as int + 1)[e] == evs[e]);
    }
    let hd = chead6(trs[b], trs[l], common, writers, may, inits);
    assert(cinv6(evs, b, nb, l, e, rs, trs, l, hd)) by {
        reveal(cseg_ready);
    }
    let q = lemma_cfind6(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, chk, hd, 0);
    let (ctr, ccodes) = lemma_cgtrace(chk, evs, l, rs, hd, q + 1);
    let trp = trs.take(b + 1);
    let codesp = codes.take(b);
    let x = kmix(trs[b].s, trs[l].s);
    assert(cpath6(evs, d0, b as nat, l as nat, rs, false, us, common, writers, may, inits, ch, trp,
        codesp, x, hd, chk, q + 1, ctr, ccodes)) by {
        reveal(cpath6);
        reveal(cseg_ready);
        assert(forall|k: int| 0 <= k < q ==> #[trigger] ccodes[k] == WATCHED_OK);
    }
    assert(ccheck6(evs, d0, b as nat, l as nat, rs, false, us, common, writers, may, inits));
}

/// Case (C) of theorem 23: the check of the iteration whose latch check fails first reports in
/// it or fails its latch check, for any resets.
#[verifier::spinoff_prover]
#[verifier::rlimit(160)]
pub proof fn lemma_ccase6_latch(evs: Seq<TEv>, d0: XDrv, ls: Seq<nat>, y: Option<nat>,
    tt: Option<nat>, tp: nat, tr0: Seq<XDrv>, codes0: Seq<u8>, m: nat, j: int, rs: Seq<bool>,
    us: Seq<(nat, bool)>, common: u8, writers: u8, may: u8, inits: u8)
    requires
        xinit(d0),
        no_int(evs),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        cloop(evs, ls),
        xsel_ok(evs, (evs.len() - 1) as nat, y, tt, tp),
        xreport(xch(y, tt, xsl(evs, (evs.len() - 1) as nat, d0.s.exposed_values, y, tt, 0u8)),
            evs, tr0, codes0, m, cd00(d0)),
        0 < j < ls.len(),
        ls[j] <= m,
        klatch_u(tr0[ls[j - 1] as int].s, tr0[ls[0] as int].s, tr0[ls[0] as int].tags, us, common,
            writers, may, inits),
        !klatch_u(tr0[ls[j] as int].s, tr0[ls[0] as int].s, tr0[ls[0] as int].tags, us, common,
            writers, may, inits),
        forall|q: int| 0 <= q < us.len() ==> (#[trigger] us[q]).0 < tree_run(evs.take(
            ls[0] as int))->Ok_0.count,
        rs.len() == ls[j] - ls[j - 1],
    ensures
        ccheck6(evs, d0, ls[0], ls[j - 1], rs, true, us, common, writers, may, inits),
{
    hide(cvctx);
    hide(cinv6);
    hide(cseg_ready);
    hide(xtrace);
    hide(xreport);
    hide(cpath6);
    hide(chead6);
    hide(cgstep);
    hide(cgcode);
    hide(klatch);
    hide(krim);
    hide(crel6);
    hide(cctx);
    let kk = (evs.len() - 1) as nat;
    let b = ls[0] as int;
    let l = ls[j - 1] as int;
    let e = ls[j] as int;
    assert(ls[j - 1] < ls[j]);
    assert(m < evs.len()) by {
        reveal(xreport);
    }
    let (trs, codes) = lemma_cseg_build(evs, d0, ls, y, tt, tp, tr0, codes0, m, j - 1, e, rs,
        e as nat, us, common, writers, may, inits);
    let nb = tree_run(evs.take(b))->Ok_0.count;
    let v = cvs(evs, b, nb, l, e, rs);
    let ch = xch(y, tt, xsl(v, kk, d0.s.exposed_values, y, tt, d0.s.expose_slots));
    let ve = v.take(e);
    assert(cvctx(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes)) by {
        reveal(cseg_ready);
    }
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, e);
    lemma_cv_at(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, b);
    assert(xtrace(ch, ve, trs, codes)) by {
        reveal(cvctx);
    }
    let chk = cchk(ch, trs[e]);
    lemma_cagree6(ch, ve, trs, codes, l as nat, e as nat);
    assert forall|k: int| l <= k < e implies cagree_at(ch, chk, evs[k], #[trigger] trs[k]) by {
        assert(ve[k] == v[k]);
        if evs[k] is Retag {
            assert(v[k] == evs[k]);
        }
    }
    let hd = chead6(trs[b], trs[l], common, writers, may, inits);
    assert(cinv6(evs, b, nb, l, e, rs, trs, l, hd)) by {
        reveal(cseg_ready);
    }
    let q = lemma_cfind6_latch(evs, b, nb, l, e, rs, kk, y, tt, ch, ve, trs, codes, chk, hd, 0);
    let trp = trs.take(b + 1);
    let codesp = codes.take(b);
    let x = kmix(trs[b].s, trs[l].s);
    if q < e - l {
        let (ctr, ccodes) = lemma_cgtrace(chk, evs, l, rs, hd, q + 1);
        assert(cpath6(evs, d0, b as nat, l as nat, rs, true, us, common, writers, may, inits, ch, trp,
            codesp, x, hd, chk, q + 1, ctr, ccodes)) by {
            reveal(cpath6);
            reveal(cseg_ready);
            assert(forall|k: int| 0 <= k < q ==> #[trigger] ccodes[k] == WATCHED_OK);
        }
        assert(ccheck6(evs, d0, b as nat, l as nat, rs, true, us, common, writers, may, inits));
    } else {
        let (ctr, ccodes) = lemma_cgtrace(chk, evs, l, rs, hd, q);
        let dke = crun_st(chk, evs, l, rs, hd, q);
        let ae = tree_run(v.take(e))->Ok_0;
        assert(crel6(ae, trs[e], dke) && cknows(evs, nb, l, rs, e, dke)) by {
            reveal(cinv6);
        }
        lemma_crel6_get(ae, trs[e], dke, 0);
        // The `W` and `T` part of the instance's latch check fails at `e`.
        let e0 = evs.take(m as int + 1);
        let ch0 = xch(y, tt, xsl(evs, kk, d0.s.exposed_values, y, tt, 0u8));
        assert(xtrace(ch0, e0, tr0, codes0) && tr0[0] == cd00(d0)) by {
            reveal(xreport);
        }
        assert(e0.take(b) =~= evs.take(b));
        assert(e0.take(e) =~= evs.take(e));
        lemma_no_int_take(evs, m as int + 1);
        lemma_ck0_run(ch0, e0, tr0, codes0, b as nat);
        lemma_nolost_run(ch0, e0, tr0, codes0, e as nat);
        assert(!kslot(tr0[b].s, 2).chosen && !kslot(tr0[b].s, 3).chosen && !kslot(tr0[b].s,
            4).chosen && !kslot(tr0[b].s, 5).chosen);
        assert(cwt(tr0[b], trs[b]) && cwt(tr0[e], trs[e]));
        lemma_klatch_mix(tr0[b], tr0[e], trs[b], trs[e], common, writers, may, inits);
        let es = trs[b].s;
        assert(cwbits(tr0[b], trs[b]));
        lemma_cusable_mix(evs, d0, y, tt, tr0, codes0, m, trs, ve, ch, codes, b as nat, e as nat,
            us);
        if klatch_u(dke.s, es, trs[b].tags, us, common, writers, may, inits) {
            lemma_cctx_get(tree_run(v.take(b))->Ok_0, trs[b]);
            lemma_tree_take_ok(evs, l, kk as int);
            lemma_count_grows(evs, b, l);
            lemma_count_grows(evs, l, e);
            assert forall|jj: int| 0 <= jj < 2 && #[trigger] kslot(es, jj).chosen implies kslot(
                trs[e].s, jj).chosen && clive(dke, trs[e].hold[jj]) by {
                lemma_xhold_run6(ch, ve, trs, codes, b as nat, e as nat, jj);
                let hh = trs[b].hold[jj];
                assert(hh < nb);
                assert(cknown(evs, nb, l, rs, l, hh));
                lemma_cknown_mono(evs, nb, l, rs, l, e, hh);
            }
            assert(kslot(es, 0) == es.w && kslot(es, 1) == es.t);
            lemma_clatch6(ae, trs[e], dke, es, common, writers, may, inits);
            lemma_kusable_crel(ae, trs[e], dke, es, trs[b].tags, us);
            assert(false);
        }
        assert(ctr[q as int] == dke);
        assert(trp[b] == trs[b]) by {
            reveal(xtrace);
        }
        assert(!klatch_u(ctr[q as int].s, trp[b].s, trp[b].tags, us, common, writers, may, inits));
        assert(cpath6(evs, d0, b as nat, l as nat, rs, true, us, common, writers, may, inits, ch, trp,
            codesp, x, hd, chk, q, ctr, ccodes)) by {
            reveal(cpath6);
            reveal(cseg_ready);
            assert(forall|k: int| 0 <= k < q ==> #[trigger] ccodes[k] == WATCHED_OK);
        }
        assert(ccheck6(evs, d0, b as nat, l as nat, rs, true, us, common, writers, may, inits));
    }
}

/// The first latch check with the `usable` clauses among the heads `ls[j..=i]` that fails, if
/// any (`lemma_cfirst_fail` with `klatch_u`).
pub proof fn lemma_cfirst_fail_u(tr: Seq<XDrv>, ls: Seq<nat>, us: Seq<(nat, bool)>, i: int, j: int,
    common: u8, writers: u8, may: u8, inits: u8) -> (r: Option<int>)
    requires
        1 <= j <= i + 1,
        i < ls.len(),
        forall|jj: int|
            1 <= jj < j ==> klatch_u(tr[#[trigger] ls[jj] as int].s, tr[ls[0] as int].s, tr[
                ls[0] as int].tags, us, common, writers, may, inits),
    ensures
        r is None ==> forall|jj: int|
            1 <= jj <= i ==> klatch_u(tr[#[trigger] ls[jj] as int].s, tr[ls[0] as int].s, tr[
                ls[0] as int].tags, us, common, writers, may, inits),
        r is Some ==> 1 <= r->Some_0 <= i && !klatch_u(tr[ls[r->Some_0] as int].s, tr[
            ls[0] as int].s, tr[ls[0] as int].tags, us, common, writers, may, inits) && forall|jj: int|
            1 <= jj < r->Some_0 ==> klatch_u(tr[#[trigger] ls[jj] as int].s, tr[ls[0] as int].s,
                tr[ls[0] as int].tags, us, common, writers, may, inits),
    decreases i + 1 - j,
{
    if j > i {
        None
    } else if !klatch_u(tr[ls[j] as int].s, tr[ls[0] as int].s, tr[ls[0] as int].tags, us, common,
        writers, may, inits) {
        Some(j)
    } else {
        lemma_cfirst_fail_u(tr, ls, us, i, j + 1, common, writers, may, inits)
    }
}

/// Theorem 23 (loop contracts, any `k`). Take a run of events without pointers created from
/// integers, that follows Kani's frames (A5), which the tree accepts up to its last event and
/// rejects at its last event, through a loop with heads `ls` (the entry and the ends of its
/// iterations) that ends no protector of a tag older than the loop (L2) and in which the tags an
/// iteration creates are unprotected at the next head (L4). Then for any start `d0` of the code,
/// with any number of exposure slots, Kani's contract check reports: the code's run before the
/// loop reports; or, in the iteration that contains the report of theorem 20's `k = 0` instance,
/// or in the iteration whose latch check fails first, whatever pointers the iteration resets,
/// some path of the check (the run before the loop, a state the head produces, a contract run
/// with some choices of the slots) reports in the iteration or fails its latch check. The paths
/// differ from theorem 22's in their choice of exposure slots: for each iteration and resets,
/// the first `k` tags exposed before the loop and seen exposed in the iteration. The check has
/// the loop's `usable` clauses `us` (pointers older than the loop, which code after it uses):
/// the head assumes them and the latch checks them. A path starts the iteration from the run
/// before the loop: CBMC's first iteration of the loop, which Kani's check runs before the
/// checked one with the same slot choices, is not part of it.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn theorem_kcontract6(evs: Seq<TEv>, d0: XDrv, ls: Seq<nat>, us: Seq<(nat, bool)>,
    common: u8, writers: u8, may: u8, inits: u8)
    requires
        xinit(d0),
        no_int(evs),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
        cloop(evs, ls),
        forall|q: int| 0 <= q < us.len() ==> (#[trigger] us[q]).0 < tree_run(evs.take(
            ls[0] as int))->Ok_0.count,
    ensures
        ccaught6(evs, d0, ls, us, common, writers, may, inits),
{
    hide(xreport);
    hide(ccheck6);
    hide(cvctx);
    hide(klatch);
    let r = lemma_kinst0(evs, d0);
    let (y, tt, tp, tr0, codes0, m) = r;
    let kk = (evs.len() - 1) as nat;
    let b = ls[0];
    assert(m < evs.len()) by {
        reveal(xreport);
    }
    lemma_cloop_seg(evs, ls, 0);
    if m < b {
        // Case (A): before the loop, the segment's instance at `m` is a run of the code.
        assert(evs.drop_last() =~= evs.take(kk as int));
        lemma_tree_take_ok(evs, m as int, kk as int);
        let nbm = tree_run(evs.take(m as int))->Ok_0.count;
        let rs0: Seq<bool> = Seq::empty();
        let (trs, codes) = lemma_kinst6(evs, m as int, nbm, m as int, m as int, rs0, d0, y, tt,
            tp, tr0, codes0, m, m + 1);
        let v = cvs(evs, m as int, nbm, m as int, m as int, rs0);
        let ch = xch(y, tt, xsl(v, kk, d0.s.exposed_values, y, tt, d0.s.expose_slots));
        assert(!(evs[m as int] is Expose)) by {
            reveal(xreport);
            let ch0 = xch(y, tt, xsl(evs, kk, d0.s.exposed_values, y, tt, 0u8));
            assert(xstep(ch0, tr0[m as int], evs.take(m as int + 1)[m as int], codes0[m as int],
                tr0[m + 1 as int]));
            assert(evs.take(m as int + 1)[m as int] == evs[m as int]);
        }
        assert(v.take(m as int + 1) =~= evs.take(m as int + 1));
        assert(xtrace(ch, v.take(m as int + 1), trs, codes)) by {
            reveal(cvctx);
        }
        assert(xreport(ch, evs, trs, codes, m, d0)) by {
            reveal(xreport);
        }
        assert(m < ls[0]);
    } else {
        let i = lemma_cfind_seg(ls, m, 0);
        let rf = lemma_cfirst_fail_u(tr0, ls, us, i, 1, common, writers, may, inits);
        match rf {
            None => {
                assert(klatch_u(tr0[ls[i] as int].s, tr0[ls[0] as int].s, tr0[ls[0] as int].tags,
                    us, common, writers, may, inits)) by {
                    if i == 0 {
                        lemma_klatch_refl(tr0[ls[0] as int].s, common, writers, may, inits);
                        lemma_kusable_refl(tr0[ls[0] as int].s, tr0[ls[0] as int].tags, us);
                    }
                }
                assert forall|rs: Seq<bool>| rs.len() == m + 1 - ls[i] implies #[trigger] ccheck6(
                    evs, d0, ls[0], ls[i], rs, false, us, common, writers, may, inits) by {
                    lemma_ccase6_report(evs, d0, ls, y, tt, tp, tr0, codes0, m, i, rs, us, common,
                        writers, may, inits);
                }
                assert(cseg_caught6(evs, d0, ls, us, i, m, common, writers, may, inits));
            },
            Some(j) => {
                assert(ls[j] <= ls[i]) by {
                    if j < i {
                        assert(ls[j] < ls[i]);
                    }
                }
                assert(klatch_u(tr0[ls[j - 1] as int].s, tr0[ls[0] as int].s, tr0[
                    ls[0] as int].tags, us, common, writers, may, inits)) by {
                    if j - 1 == 0 {
                        lemma_klatch_refl(tr0[ls[0] as int].s, common, writers, may, inits);
                        lemma_kusable_refl(tr0[ls[0] as int].s, tr0[ls[0] as int].tags, us);
                    }
                }
                assert forall|rs: Seq<bool>| rs.len() == ls[j] - ls[j - 1] implies #[trigger] ccheck6(
                    evs, d0, ls[0], ls[j - 1], rs, true, us, common, writers, may, inits) by {
                    lemma_ccase6_latch(evs, d0, ls, y, tt, tp, tr0, codes0, m, j, rs, us, common,
                        writers, may, inits);
                }
                assert(citer_caught6(evs, d0, ls, us, j, common, writers, may, inits));
            },
        }
    }
}

} // verus!
