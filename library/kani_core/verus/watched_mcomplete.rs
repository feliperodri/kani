// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Theorem 19 for the mask code Kani runs (`kani_aliasing_watched_monitor_m!`, with
//! `--cfg watched_annot`): the runs of theorems 14 to 19 (`xtrace`, pointers created from
//! integers included) made by the mask code's entry points. A run of the mask code with the
//! compiler's hints, wherever they are right, is on the view the `k`-slot run with the same
//! choices (`lemma_mxtrace_view`); that run is a function of the choices
//! (`lemma_xtrace_unique`); so the choices of theorem 19 make every run of the mask code report
//! at the violating event or before it (`theorem_mcomplete`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{WATCHED_OK, WATCHED_EXPOSED_TAG, WATCHED_ROOT_TAG};
use crate::watched_kspec::*;
use crate::watched_wild::a5_frames;
use crate::watched_kwild::*;
use crate::watched_kinst::*;
use crate::watched_knoexp::{xnoexp, xreport_noexp, theorem_kcomplete_noexp};
use crate::watched_compose::no_int;
use crate::watched_impl_m::{
    WatchedState, mview, minv, minit, maccess_fn, mnb_plan, mnb_tag, mnb_rel, mend_fn,
    mdealloc_fn, mexpose_fn, lemma_maccess, lemma_mnb, lemma_mend, lemma_mdealloc,
    lemma_mexpose, lemma_minit, lemma_mhint, lemma_mhint_nb,
};

verus! {

/// The mask code's run on wildcard runs: the mask state, the tags it returned, and the proof's
/// bookkeeping of `XDrv` (the tag each slot holds, the root of each wildcard tree), which is
/// not code state.
pub struct MXDrv {
    pub s: WatchedState,
    pub tags: Seq<u8>,
    pub hold: Seq<nat>,
    pub roots: Seq<nat>,
}

pub open spec fn mxview(d: MXDrv) -> XDrv {
    XDrv { s: mview(d.s), tags: d.tags, hold: d.hold, roots: d.roots }
}

/// The start: `watched_initialize`'s state, with `exposed_values` set or not (`note_exposed`).
pub open spec fn mxinit(d: MXDrv) -> bool {
    &&& minit(WatchedState { exposed_values: false, ..d.s }, d.s.tracked_object_id,
        d.s.tracked_offset, d.s.expose_slots)
    &&& d.tags == seq![WATCHED_ROOT_TAG]
    &&& d.hold.len() == 6
    &&& d.roots.len() == 14
}

/// One event of the mask code, with the hint `mw` the compiler gives the site
/// (`watched_access_hint`, `watched_new_borrow_hint`, `watched_dealloc_hint`,
/// `watched_end_protector`, `watched_expose`), as `xstep` calls the `k`-slot functions.
pub open spec fn mxstep(ch: spec_fn(nat) -> u8, mw: bool, d: MXDrv, ev: TEv, code: u8, d2: MXDrv)
    -> bool {
    let v = mxview(d);
    match ev {
        TEv::Access(p, wr) => {
            let r = maccess_fn(d.s, xtag(v, p), wr, mw);
            code == r.0 && d2 == MXDrv { s: r.1, ..d }
        },
        TEv::Retag(p, g) => {
            let tag = xtag(v, p);
            let rd = if g.covers && !new_is_cell(g) {
                maccess_fn(d.s, tag, false, mw)
            } else {
                (WATCHED_OK, d.s)
            };
            let n = d.tags.len() as nat;
            let pl = mnb_plan(rd.1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch(n), mw);
            let r = mnb_tag(rd.1, tag, pl);
            let x = xnew(ch(n), XDrv { s: mview(rd.1), ..v }, p, g, mview(d2.s));
            &&& code == rd.0
            &&& mnb_rel(rd.1, d2.s, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, g.is_strong, ch(n), mw, r)
            &&& d2.tags == (if xadds(v, p, g) {
                d.tags.push(r)
            } else {
                d.tags
            })
            &&& d2.hold == x.hold
            &&& d2.roots == x.roots
        },
        TEv::EndProt(t) => if t < d.tags.len() {
            let r = mend_fn(d.s, d.tags[t as int]);
            code == r.0 && d2 == MXDrv { s: r.1, ..d }
        } else {
            code == WATCHED_OK && d2 == d
        },
        TEv::Dealloc(p) => {
            let r = mdealloc_fn(d.s, xtag(v, p), mw);
            code == r.0 && d2 == MXDrv { s: r.1, ..d }
        },
        TEv::Expose(p) => {
            let r = mexpose_fn(d.s, xtag(v, p), true);
            r.0 && code == WATCHED_OK && d2 == MXDrv { s: r.1, ..d }
        },
    }
}

/// The hint is right: it is set wherever the pointer is one created from an integer (the
/// compiler sets it at every site where the pointer may be one).
pub open spec fn mx_hint_ok(mw: bool, d: MXDrv, ev: TEv) -> bool {
    match ev {
        TEv::Access(p, _) => xtag(mxview(d), p) == WATCHED_EXPOSED_TAG ==> mw,
        TEv::Retag(p, _) => xtag(mxview(d), p) == WATCHED_EXPOSED_TAG ==> mw,
        TEv::Dealloc(p) => xtag(mxview(d), p) == WATCHED_EXPOSED_TAG ==> mw,
        _ => true,
    }
}

/// A run of the mask code on the events `evs`, with the choices `ch` and the hints `mws`.
pub open spec fn mxtrace(ch: spec_fn(nat) -> u8, mws: Seq<bool>, evs: Seq<TEv>, tr: Seq<MXDrv>,
    codes: Seq<u8>) -> bool {
    &&& tr.len() == evs.len() + 1
    &&& codes.len() == evs.len()
    &&& mws.len() == evs.len()
    &&& mxinit(tr[0])
    &&& forall|k: int|
        0 <= k < evs.len() ==> #[trigger] mxstep(ch, mws[k], tr[k], evs[k], codes[k], tr[k + 1])
}

/// Every hint of the run is right.
pub open spec fn mx_hints_ok(mws: Seq<bool>, evs: Seq<TEv>, tr: Seq<MXDrv>) -> bool {
    forall|k: int| 0 <= k < evs.len() ==> #[trigger] mx_hint_ok(mws[k], tr[k], evs[k])
}

pub open spec fn mxtr_view(tr: Seq<MXDrv>) -> Seq<XDrv> {
    Seq::new(tr.len(), |i: int| mxview(tr[i]))
}

/// The start on the view.
pub proof fn lemma_mxinit(d: MXDrv)
    requires
        mxinit(d),
    ensures
        xinit(mxview(d)),
        minv(d.s),
{
    let z = WatchedState { exposed_values: false, ..d.s };
    lemma_minit(z, d.s.tracked_object_id, d.s.tracked_offset, d.s.expose_slots);
    assert(mview(z) == KState { exposed_values: false, ..mview(d.s) });
}

/// A right hint is `true` for the functions: where it is `false`, the tag is not
/// `WATCHED_EXPOSED_TAG`, and there the hint does not matter.
pub proof fn lemma_mx_hint(s: WatchedState, s2: WatchedState, tag: u8, mw: bool, wr: bool,
    in_object: bool, covers: bool, in_cell: bool, freeze: bool, is_shared: bool,
    is_protected: bool, is_strong: bool, choice: u8, r: u8)
    requires
        tag == WATCHED_EXPOSED_TAG ==> mw,
    ensures
        maccess_fn(s, tag, wr, mw) == maccess_fn(s, tag, wr, true),
        mdealloc_fn(s, tag, mw) == mdealloc_fn(s, tag, true),
        mnb_plan(s, tag, in_object, covers, in_cell, freeze, is_shared, is_protected, choice, mw)
            == mnb_plan(s, tag, in_object, covers, in_cell, freeze, is_shared, is_protected,
            choice, true),
        mnb_rel(s, s2, tag, in_object, covers, in_cell, freeze, is_shared, is_protected, is_strong,
            choice, mw, r) == mnb_rel(s, s2, tag, in_object, covers, in_cell, freeze, is_shared,
            is_protected, is_strong, choice, true, r),
{
    if !mw {
        lemma_mhint(s, tag, wr, mw, in_object, covers, in_cell, freeze, is_shared, is_protected,
            choice);
        lemma_mhint_nb(s, s2, tag, mw, in_object, covers, in_cell, freeze, is_shared,
            is_protected, is_strong, choice, r);
    }
}

/// The retag on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mxstep_retag(ch: spec_fn(nat) -> u8, mw: bool, d: MXDrv, p: TPtr, g: Retag,
    code: u8, d2: MXDrv)
    requires
        minv(d.s),
        mx_hint_ok(mw, d, TEv::Retag(p, g)),
        mxstep(ch, mw, d, TEv::Retag(p, g), code, d2),
    ensures
        xstep(ch, mxview(d), TEv::Retag(p, g), code, mxview(d2)),
        minv(d2.s),
{
    hide(maccess_fn);
    hide(kaccess);
    hide(mnb_rel);
    hide(mnb_plan);
    hide(mnb_tag);
    hide(knb_state);
    hide(knb_tag);
    hide(knb_plan);
    let v = mxview(d);
    let tag = xtag(v, p);
    let n = d.tags.len() as nat;
    let reads = g.covers && !new_is_cell(g);
    let rd = if reads {
        maccess_fn(d.s, tag, false, mw)
    } else {
        (WATCHED_OK, d.s)
    };
    let krd = if reads {
        kaccess(v.s, tag, false, true)
    } else {
        (WATCHED_OK, v.s)
    };
    lemma_mx_hint(d.s, d2.s, tag, mw, false, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, g.is_strong, ch(n), 0u8);
    if reads {
        lemma_maccess(d.s, tag, false, true);
    }
    assert(rd.0 == krd.0 && mview(rd.1) == krd.1 && minv(rd.1));
    let pl = mnb_plan(rd.1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, ch(n), mw);
    let r = mnb_tag(rd.1, tag, pl);
    lemma_mx_hint(rd.1, d2.s, tag, mw, false, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, g.is_strong, ch(n), r);
    assert(mnb_rel(rd.1, d2.s, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, g.is_strong, ch(n), true, r));
    lemma_mnb(rd.1, d2.s, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, ch(n), true, r);
    let ks = knb_state(krd.1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, g.is_strong, ch(n), true);
    let kt = knb_tag(krd.1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, ch(n), true);
    assert(mview(d2.s) == ks);
    assert(r == kt);
    let x = xnew(ch(n), XDrv { s: krd.1, ..v }, p, g, ks);
    assert(XDrv { s: mview(rd.1), ..v } == XDrv { s: krd.1, ..v });
    assert(xadds(XDrv { s: krd.1, ..v }, p, g) == xadds(v, p, g));
    assert(x.tags == d2.tags);
    assert(mxview(d2) == x);
}

/// One event of the mask code is, on the view, the event of the `k`-slot run.
pub proof fn lemma_mxstep(ch: spec_fn(nat) -> u8, mw: bool, d: MXDrv, ev: TEv, code: u8,
    d2: MXDrv)
    requires
        minv(d.s),
        mx_hint_ok(mw, d, ev),
        mxstep(ch, mw, d, ev, code, d2),
    ensures
        xstep(ch, mxview(d), ev, code, mxview(d2)),
        minv(d2.s),
{
    hide(maccess_fn);
    hide(kaccess);
    hide(mend_fn);
    hide(kend);
    hide(mdealloc_fn);
    hide(kdealloc);
    hide(mexpose_fn);
    hide(kexpose);
    let v = mxview(d);
    match ev {
        TEv::Access(p, wr) => {
            let tag = xtag(v, p);
            lemma_mx_hint(d.s, d.s, tag, mw, wr, true, false, false, false, false, false, false,
                0u8, 0u8);
            lemma_maccess(d.s, tag, wr, true);
        },
        TEv::Retag(p, g) => {
            lemma_mxstep_retag(ch, mw, d, p, g, code, d2);
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_mend(d.s, d.tags[t as int]);
            }
        },
        TEv::Dealloc(p) => {
            let tag = xtag(v, p);
            lemma_mx_hint(d.s, d.s, tag, mw, true, true, false, false, false, false, false, false,
                0u8, 0u8);
            lemma_mdealloc(d.s, tag, true);
        },
        TEv::Expose(p) => {
            lemma_mexpose(d.s, xtag(v, p), true);
        },
    }
}

/// Every state of a run of the mask code keeps `minv`.
pub proof fn lemma_mxrun(ch: spec_fn(nat) -> u8, mws: Seq<bool>, evs: Seq<TEv>, tr: Seq<MXDrv>,
    codes: Seq<u8>, k: nat)
    requires
        mxtrace(ch, mws, evs, tr, codes),
        mx_hints_ok(mws, evs, tr),
        k <= evs.len(),
    ensures
        minv(tr[k as int].s),
        forall|j: int| 0 <= j < k ==> #[trigger] xstep(ch, mxview(tr[j]), evs[j], codes[j],
            mxview(tr[j + 1])),
    decreases k,
{
    hide(xstep);
    hide(mxstep);
    hide(mx_hint_ok);
    hide(mxinit);
    hide(mxview);
    if k == 0 {
        reveal(mxinit);
        lemma_mxinit(tr[0]);
    } else {
        let k1 = (k - 1) as nat;
        lemma_mxrun(ch, mws, evs, tr, codes, k1);
        assert(mxstep(ch, mws[k1 as int], tr[k1 as int], evs[k1 as int], codes[k1 as int],
            tr[k1 as int + 1]));
        assert(mx_hint_ok(mws[k1 as int], tr[k1 as int], evs[k1 as int]));
        lemma_mxstep(ch, mws[k1 as int], tr[k1 as int], evs[k1 as int], codes[k1 as int],
            tr[k1 as int + 1]);
        assert(k1 as int + 1 == k as int);
        assert forall|j: int| 0 <= j < k implies #[trigger] xstep(ch, mxview(tr[j]), evs[j],
            codes[j], mxview(tr[j + 1])) by {
            if j < k1 {
            } else {
                assert(j == k1);
            }
        }
    }
}

/// A run of the mask code with right hints is, on the view, a run of the `k`-slot code
/// (`xtrace`) with the same choices and the same codes.
pub proof fn lemma_mxtrace_view(ch: spec_fn(nat) -> u8, mws: Seq<bool>, evs: Seq<TEv>,
    tr: Seq<MXDrv>, codes: Seq<u8>)
    requires
        mxtrace(ch, mws, evs, tr, codes),
        mx_hints_ok(mws, evs, tr),
    ensures
        xtrace(ch, evs, mxtr_view(tr), codes),
        mxtr_view(tr)[0] == mxview(tr[0]),
{
    hide(xstep);
    lemma_mxrun(ch, mws, evs, tr, codes, evs.len());
    let w = mxtr_view(tr);
    lemma_mxinit(tr[0]);
    assert(w[0] == mxview(tr[0]));
    assert forall|k: int| 0 <= k < evs.len() implies #[trigger] xstep(ch, w[k], evs[k], codes[k],
        w[k + 1]) by {
        assert(w[k] == mxview(tr[k]));
        assert(w[k + 1] == mxview(tr[k + 1]));
    }
}

/// `xstep` is a function of the state, the event and the choices.
pub proof fn lemma_xstep_fun(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv, c1: u8, d1: XDrv, c2: u8,
    d2: XDrv)
    requires
        xstep(ch, d, ev, c1, d1),
        xstep(ch, d, ev, c2, d2),
    ensures
        c1 == c2,
        d1 == d2,
{
}

/// Two runs of the `k`-slot code with the same choices, events and start are the same run.
pub proof fn lemma_xtrace_unique(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, t1: Seq<XDrv>,
    c1: Seq<u8>, t2: Seq<XDrv>, c2: Seq<u8>, k: nat)
    requires
        xtrace(ch, evs, t1, c1),
        xtrace(ch, evs, t2, c2),
        t1[0] == t2[0],
        k <= evs.len(),
    ensures
        t1[k as int] == t2[k as int],
        forall|j: int| 0 <= j < k ==> #[trigger] c1[j] == c2[j],
    decreases k,
{
    hide(xstep);
    if k > 0 {
        let k1 = (k - 1) as nat;
        lemma_xtrace_unique(ch, evs, t1, c1, t2, c2, k1);
        assert(xstep(ch, t1[k1 as int], evs[k1 as int], c1[k1 as int], t1[k1 as int + 1]));
        assert(xstep(ch, t2[k1 as int], evs[k1 as int], c2[k1 as int], t2[k1 as int + 1]));
        lemma_xstep_fun(ch, t1[k1 as int], evs[k1 as int], c1[k1 as int], t1[k1 as int + 1],
            c2[k1 as int], t2[k1 as int + 1]);
        assert(k1 as int + 1 == k as int);
    }
}

/// What theorem 19m gives: for the choices `ch`, every run of the mask code with right hints on
/// the first `m + 1` events, from `md0`, reports `OK` before event `m` and not at it.
pub open spec fn mxreport(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, m: nat, md0: MXDrv) -> bool {
    &&& m < evs.len()
    &&& forall|mws: Seq<bool>, tr: Seq<MXDrv>, codes: Seq<u8>|
        #[trigger] mxtrace(ch, mws, evs.take(m as int + 1), tr, codes) && mx_hints_ok(mws,
            evs.take(m as int + 1), tr) && tr[0] == md0 ==> {
            &&& codes[m as int] != WATCHED_OK
            &&& forall|q: int| 0 <= q < m ==> #[trigger] codes[q] == WATCHED_OK
        }
}

/// Theorem 19m (no missed failure, mask code, with pointers created from integers). Take a run
/// of events that follows Kani's frames (A5), which the tree accepts up to its last event and
/// rejects at its last event. Then for any start of the mask code (any number of exposure
/// slots, with or without `note_exposed`), some choice of the slots and some event `m` at or
/// before the last make every run of the mask code with those choices and right hints report
/// `OK` before `m` and undefined behavior or a fail-closed code at `m`. (Such a run exists: the
/// entry points are total, verified functions without preconditions.)
pub proof fn theorem_mcomplete(evs: Seq<TEv>, md0: MXDrv)
    requires
        mxinit(md0),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
    ensures
        exists|ch: spec_fn(nat) -> u8, m: nat| #[trigger] mxreport(ch, evs, m, md0),
{
    lemma_mxinit(md0);
    theorem_kcomplete(evs, mxview(md0));
    let (ch, ktr, kcodes, m) = choose|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>,
        m: nat| #[trigger] xreport(ch, evs, tr, codes, m, mxview(md0));
    let e = evs.take(m as int + 1);
    assert forall|mws: Seq<bool>, tr: Seq<MXDrv>, codes: Seq<u8>|
        #[trigger] mxtrace(ch, mws, e, tr, codes) && mx_hints_ok(mws, e, tr) && tr[0]
            == md0 implies {
            &&& codes[m as int] != WATCHED_OK
            &&& forall|q: int| 0 <= q < m ==> #[trigger] codes[q] == WATCHED_OK
        } by {
        lemma_mxtrace_view(ch, mws, e, tr, codes);
        lemma_xtrace_unique(ch, e, ktr, kcodes, mxtr_view(tr), codes, e.len());
        assert(kcodes[m as int] == codes[m as int]);
        assert forall|q: int| 0 <= q < m implies #[trigger] codes[q] == WATCHED_OK by {
            assert(kcodes[q] == codes[q]);
            assert(kcodes[q] == WATCHED_OK);
        }
    }
    assert(mxreport(ch, evs, m, md0));
}


/// What theorem 20m gives: theorem 19m's report, by runs whose `T` (bit 1 of the masks) is never
/// filled at a retag of a shared reference.
pub open spec fn mxreport_noexp(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, m: nat, md0: MXDrv)
    -> bool {
    &&& m < evs.len()
    &&& forall|mws: Seq<bool>, tr: Seq<MXDrv>, codes: Seq<u8>|
        #[trigger] mxtrace(ch, mws, evs.take(m as int + 1), tr, codes) && mx_hints_ok(mws,
            evs.take(m as int + 1), tr) && tr[0] == md0 ==> {
            &&& codes[m as int] != WATCHED_OK
            &&& forall|q: int| 0 <= q < m ==> #[trigger] codes[q] == WATCHED_OK
            &&& xnoexp(evs.take(m as int + 1), mxtr_view(tr))
        }
}

/// Theorem 20m (`noexp`'s remainder, mask code): theorem 20 for the mask code Kani runs, as
/// theorem 19m is theorem 19 for it.
pub proof fn theorem_mcomplete_noexp(evs: Seq<TEv>, md0: MXDrv)
    requires
        mxinit(md0),
        no_int(evs),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
    ensures
        exists|ch: spec_fn(nat) -> u8, m: nat| #[trigger] mxreport_noexp(ch, evs, m, md0),
{
    lemma_mxinit(md0);
    theorem_kcomplete_noexp(evs, mxview(md0));
    let (ch, ktr, kcodes, m) = choose|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>,
        m: nat| #[trigger] xreport_noexp(ch, evs, tr, codes, m, mxview(md0));
    let e = evs.take(m as int + 1);
    assert forall|mws: Seq<bool>, tr: Seq<MXDrv>, codes: Seq<u8>|
        #[trigger] mxtrace(ch, mws, e, tr, codes) && mx_hints_ok(mws, e, tr) && tr[0]
            == md0 implies {
            &&& codes[m as int] != WATCHED_OK
            &&& forall|q: int| 0 <= q < m ==> #[trigger] codes[q] == WATCHED_OK
            &&& xnoexp(e, mxtr_view(tr))
        } by {
        lemma_mxtrace_view(ch, mws, e, tr, codes);
        let w = mxtr_view(tr);
        lemma_xtrace_unique(ch, e, ktr, kcodes, w, codes, e.len());
        assert(kcodes[m as int] == codes[m as int]);
        assert forall|q: int| 0 <= q < m implies #[trigger] codes[q] == WATCHED_OK by {
            assert(kcodes[q] == codes[q]);
            assert(kcodes[q] == WATCHED_OK);
        }
        assert forall|k: int|
            0 <= k < e.len() && #[trigger] e[k] is Retag && e[k]->Retag_1.is_shared implies (
            kslot(w[k + 1].s, 1).chosen ==> kslot(w[k].s, 1).chosen) by {
            lemma_xtrace_unique(ch, e, ktr, kcodes, w, codes, k as nat);
            lemma_xtrace_unique(ch, e, ktr, kcodes, w, codes, (k + 1) as nat);
            assert(kslot(ktr[k + 1].s, 1).chosen ==> kslot(ktr[k].s, 1).chosen);
        }
    }
    assert(mxreport_noexp(ch, evs, m, md0));
}

} // verus!
