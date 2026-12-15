// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Several loops and nested loops with exposure slots: theorem 19's instance on a path's
//! virtual run, which keeps the exposures the path sees. Its `W` and `T` behave as those of the
//! `k = 0` instance, whatever the virtual run keeps (`lemma_kinst_keep`); its exposure slots
//! hold only tags the virtual run exposes (`lemma_xexp_list_at`), and do not change over events
//! that expose nothing and fill none of them (`lemma_still_keep`).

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
use crate::watched_kcontract6r::*;

verus! {

/// Theorem 19's instance on the virtual run that keeps the exposures `keep` says, over its first
/// `i` events (up to the report at `m` of the `k = 0` instance `tr0`): it exists, its `W` and `T`
/// behave as `tr0`'s, so it reports `OK` before `m` and reports at `m`.
pub proof fn lemma_kinst_keep(evs: Seq<TEv>, keep: spec_fn(int) -> bool, d0: XDrv,
    y: Option<nat>, tt: Option<nat>, tp: nat, tr0: Seq<XDrv>, codes0: Seq<u8>, m: nat, i: nat) -> (r:
    (Seq<XDrv>, Seq<u8>))
    requires
        xinit(d0),
        no_int(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        xsel_ok(evs, (evs.len() - 1) as nat, y, tt, tp),
        xreport(xch(y, tt, xsl(evs, (evs.len() - 1) as nat, d0.s.exposed_values, y, tt, 0u8)),
            evs, tr0, codes0, m, cd00(d0)),
        i <= m + 1,
    ensures
        ({
            let kk = (evs.len() - 1) as nat;
            let v = cvirt(evs, keep, (evs.len() + 1) as nat);
            let ch = xch(y, tt, xsl(v, kk, d0.s.exposed_values, y, tt, d0.s.expose_slots));
            &&& r.0[0] == d0
            &&& xtrace(ch, v.take(i as int), r.0, r.1)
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
    let v = cvirt(evs, keep, n);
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


/// A tag of the exposure list was exposed by an event before `mm`, while it existed.
pub proof fn lemma_xexp_list_at(v: Seq<TEv>, mm: nat, el: spec_fn(nat) -> bool, x: nat) -> (t: nat)
    requires
        mm <= v.len(),
        xexp_list(v, mm, el).contains(x),
    ensures
        t < mm,
        v[t as int] == TEv::Expose(TPtr::Tag(x)),
        x < tree_run(v.take(t as int))->Ok_0.count,
    decreases mm,
{
    if mm == 0 {
        assert(xexp_list(v, mm, el) =~= Seq::<nat>::empty());
        assert(false);
        0
    } else {
        let u = (mm - 1) as nat;
        let l = xexp_list(v, u, el);
        if l.contains(x) {
            lemma_xexp_list_at(v, u, el, x)
        } else {
            let a = tree_run(v.take(u as int))->Ok_0;
            match v[u as int] {
                TEv::Expose(TPtr::Tag(e)) => {
                    if e < a.count && el(e) && !l.contains(e) {
                        assert(xexp_list(v, mm, el) == l.push(e));
                        if e != x {
                            assert(!l.push(e).contains(x)) by {
                                if l.push(e).contains(x) {
                                    let k = choose|k: int|
                                        0 <= k < l.push(e).len() && l.push(e)[k] == x;
                                    if k < l.len() {
                                        assert(l[k] == x);
                                    }
                                }
                            }
                        }
                    } else {
                        assert(xexp_list(v, mm, el) == l);
                    }
                },
                _ => {
                    assert(xexp_list(v, mm, el) == l);
                },
            }
            u
        }
    }
}

/// The exposure slots of a run do not change over events `b..t` that expose nothing and fill no
/// exposure slot.
pub proof fn lemma_still_keep(ch: spec_fn(nat) -> u8, ve: Seq<TEv>, trs: Seq<XDrv>, codes: Seq<u8>,
    b: int, t: int, j: int)
    requires
        xtrace(ch, ve, trs, codes),
        no_int(ve),
        0 <= b <= t <= ve.len(),
        tree_ok(ve.take(t)),
        forall|q: int| b <= q < t ==> !(#[trigger] ve[q] is Expose),
        forall|q: int|
            b <= q < t && #[trigger] ve[q] is Retag && xadds(trs[q], ve[q]->Retag_0, ve[q]->Retag_1)
                ==> !(2 <= ch(trs[q].tags.len() as nat) < 6),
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
        lemma_tree_take_ok(ve, u, t);
        lemma_still_keep(ch, ve, trs, codes, b, u, j);
        lemma_cctx_run(ch, ve, trs, codes, u as nat);
        lemma_nolost_run(ch, ve, trs, codes, u as nat);
        let ev = ve[u];
        assert(!(ev is Expose));
        assert(no_int_ev(ev));
        assert(xstep(ch, trs[u], ev, codes[u], trs[u + 1]));
        lemma_estill_step(ch, tree_run(ve.take(u))->Ok_0, trs[u], ev, codes[u], trs[u + 1], j);
        assert(u + 1 == t);
        reveal(ekeep);
    }
}

} // verus!
