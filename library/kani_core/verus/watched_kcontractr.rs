// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Loop contracts along runs, for the fragment without exposure slots (`k = 0`) and without
//! pointers created from integers: the unrolled run's invariants, the contract run of a segment
//! (`lemma_cseg`), its start at a head (`lemma_chead`), the latch, and the final theorem.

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
use crate::watched_kcompose::{lemma_kend_parts, lemma_m6_bit6, kpick};

verus! {

// =============================================================================================
// The unrolled run without exposure slots
// =============================================================================================

/// What the unrolled run keeps without exposure slots and pointers created from integers.
pub open spec fn ck0(d: XDrv, ev0: bool) -> bool {
    &&& !d.s.lost
    &&& d.s.expose_slots == 0
    &&& d.s.exposed_values == ev0
    &&& forall|j: int| 2 <= j < 6 ==> !(#[trigger] kslot(d.s, j)).chosen
}

/// The facts of the unrolled run at event `m`.
pub proof fn lemma_cctx_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        m <= evs.len(),
        tree_ok(evs.take(m as int)),
    ensures
        cctx(tree_run(evs.take(m as int))->Ok_0, tr[m as int]),
{
    theorem_kstruct(ch, evs, tr, codes, m);
    theorem_kraw2_run(ch, evs, tr, codes, m);
    let pre = evs.take(m as int);
    assert(no_int(pre)) by {
        assert forall|i: int| 0 <= i < pre.len() implies #[trigger] no_int_ev(pre[i]) by {
            assert(pre[i] == evs[i]);
        }
    }
    lemma_noint_main(pre);
}

/// Without a tag outside the allocation's tree, there is no wildcard tree.
pub proof fn lemma_tc0(a: AbsState, d: XDrv)
    requires
        xrel(a, d),
        all_main(a),
    ensures
        d.s.tree_count == 0,
{
    lemma_xstr_get(a, d);
    if d.s.tree_count != 0 {
        assert(xroot_ok(a, d, 1));
        assert(a.nodes[d.roots[1]].main);
    }
}

/// The code of a pointer of an event: known, or the unknown tag.
pub proof fn lemma_xtag_known(a: AbsState, d: XDrv, p: TPtr)
    requires
        cctx(a, d),
        !(p is Int),
    ensures
        xtag(d, p) <= 0xCDu8 || xtag(d, p) == WATCHED_UNKNOWN_TAG,
{
    lemma_cctx_get(a, d);
    match p {
        TPtr::Tag(q) => {
            if q < d.tags.len() {
                lemma_ccode_known(a, d, q);
            }
        },
        _ => {},
    }
}

/// `kaccess` through a known code or the unknown tag keeps which slots are filled and the flags.
pub proof fn lemma_kaccess_keep(s: KState, c: u8, wr: bool, j: int)
    requires
        !s.lost,
        s.tree_count == 0,
        c <= 0xCDu8 || c == WATCHED_UNKNOWN_TAG,
        0 <= j < 6,
    ensures
        kslot(kaccess(s, c, wr, true).1, j).chosen == kslot(s, j).chosen,
        kaccess(s, c, wr, true).1.lost == s.lost,
        kaccess(s, c, wr, true).1.tree_count == s.tree_count,
        kaccess(s, c, wr, true).1.expose_slots == s.expose_slots,
        kaccess(s, c, wr, true).1.exposed_values == s.exposed_values,
{
    hide(kapply);
    hide(kwrote);
    hide(kwrote_slot);
    if c <= 0xCDu8 {
        lemma_kaccess_known_keep(s, c, wr, j);
    } else {
        let l = kbelow(c);
        let f = !kbelow(c) & 0u8;
        let r = kapply(s, l, f, wr);
        assert(kaccess(s, c, wr, true).1 == kwrote(r.1, false));
        lemma_kapply_chosen(s, l, f, wr, j);
        lemma_kapply_flags(s, l, f, wr);
        lemma_kwrote_j(r.1, false, j);
        lemma_kwrote_flags(r.1, false);
        reveal(kwrote_slot);
    }
}

/// One event of the unrolled run keeps `ck0`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ck0_step(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, ev: TEv, code: u8,
    d2: XDrv, ev0: bool)
    requires
        cctx(a, d),
        no_int_ev(ev),
        xstep(ch, d, ev, code, d2),
        ck0(d, ev0),
    ensures
        ck0(d2, ev0),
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
            assert forall|j: int| 2 <= j < 6 implies !(#[trigger] kslot(d2.s, j)).chosen by {
                lemma_kaccess_keep(s, xtag(d, p), wr, j);
            }
            lemma_kaccess_keep(s, xtag(d, p), wr, 0);
        },
        TEv::Dealloc(p) => {
            lemma_xtag_known(a, d, p);
            reveal(kdealloc);
            assert forall|j: int| 2 <= j < 6 implies !(#[trigger] kslot(d2.s, j)).chosen by {
                lemma_kaccess_keep(s, xtag(d, p), true, j);
            }
            lemma_kaccess_keep(s, xtag(d, p), true, 0);
        },
        TEv::Expose(p) => {
            lemma_kexpose_keep(s, xtag(d, p));
            assert(d2.s == kexpose(s, xtag(d, p), true).1);
            assert forall|j: int| 2 <= j < 6 implies !(#[trigger] kslot(d2.s, j)).chosen by {
                assert(!kslot(d.s, j).chosen);
                assert(kslot(d2.s, j).chosen == kslot(d.s, j).chosen);
            }
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                let c = d.tags[t as int];
                lemma_kend_flags(s, c);
                assert forall|j: int| 2 <= j < 6 implies !(#[trigger] kslot(d2.s, j)).chosen by {
                    lemma_kend_chosen(s, c, j);
                }
            }
        },
        TEv::Retag(p, g) => {
            lemma_xtag_known(a, d, p);
            let c = xtag(d, p);
            let n = d.tags.len() as nat;
            lemma_xstep_retag(ch, d, p, g, code, d2);
            let rd = cread(s, c, g);
            let s1 = rd.1;
            assert(!s1.lost && s1.tree_count == 0 && s1.expose_slots == 0 && s1.exposed_values
                == ev0 && forall|j: int| 2 <= j < 6 ==> !(#[trigger] kslot(s1, j)).chosen) by {
                if g.covers && !new_is_cell(g) {
                    assert forall|j: int| 2 <= j < 6 implies !(#[trigger] kslot(s1, j)).chosen by {
                        lemma_kaccess_keep(s, c, false, j);
                    }
                    lemma_kaccess_keep(s, c, false, 0);
                }
            }
            lemma_cnew_parts(ch(n), d, c, p, g, s1);
            if c == WATCHED_UNKNOWN_TAG {
                lemma_cnb_unknown(s1, g, ch(n));
            } else {
                lemma_cnb_known(s1, c, g, ch(n));
            }
            assert forall|j: int| 2 <= j < 6 implies !(#[trigger] kslot(d2.s, j)).chosen by {
                lemma_cnb_e(s1, c, g, ch(n), j);
            }
        },
    }
}

/// A filled slot of the unrolled run: whether it is filled after a step, and the tag it holds.
pub open spec fn chold_step(d: XDrv, ev: TEv, d2: XDrv, j: int) -> bool {
    &&& d.tags.len() <= d2.tags.len()
    &&& d2.hold.len() == 6
    &&& kslot(d.s, j).chosen ==> kslot(d2.s, j).chosen && d2.hold[j] == d.hold[j]
    &&& !kslot(d.s, j).chosen && kslot(d2.s, j).chosen ==> ev is Retag && d2.hold[j]
        == d.tags.len() && d2.tags.len() == d.tags.len() + 1
}

/// A retag's plan in the unrolled run.
pub open spec fn cplan_of(ch: spec_fn(nat) -> u8, d: XDrv, p: TPtr, g: Retag) -> KNbPlan {
    let c = xtag(d, p);
    cnb_plan(cread(d.s, c, g).1, c, g, ch(d.tags.len() as nat))
}

/// The holds of the unrolled run across a retag.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_xhold_retag(ch: spec_fn(nat) -> u8, d: XDrv, p: TPtr, g: Retag, code: u8,
    d2: XDrv, j: int)
    requires
        !d.s.lost,
        d.s.tree_count == 0,
        d.hold.len() == 6,
        xtag(d, p) <= 0xCDu8 || xtag(d, p) == WATCHED_UNKNOWN_TAG,
        !(p is Int),
        xstep(ch, d, TEv::Retag(p, g), code, d2),
        0 <= j < 6,
    ensures
        chold_step(d, TEv::Retag(p, g), d2, j),
        kslot(d2.s, j).chosen == (kslot(d.s, j).chosen || kpick(cplan_of(ch, d, p, g), j)),
        kpick(cplan_of(ch, d, p, g), j) ==> !kslot(d.s, j).chosen && xadds(d, p, g)
            && d2.hold[j] == d.tags.len(),
{
    hide(kaccess);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(xstep);
    hide(xnew);
    lemma_xstep_retag(ch, d, p, g, code, d2);
    let c = xtag(d, p);
    let n = d.tags.len() as nat;
    let s1 = cread(d.s, c, g).1;
    let pl = cnb_plan(s1, c, g, ch(n));
    assert(kslot(s1, j).chosen == kslot(d.s, j).chosen && !s1.lost && s1.tree_count == 0) by {
        if g.covers && !new_is_cell(g) {
            lemma_kaccess_keep(d.s, c, false, j);
        }
    }
    lemma_cnew_parts(ch(n), d, c, p, g, s1);
    lemma_knb_slot_j(s1, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, ch(n), true, j);
    lemma_knb_pick_free(s1, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch(n), true, j);
    let x1 = kslot(s1, j);
    let cv = g.covers && !pl.is_cell;
    let sh = g.is_shared && !pl.is_cell;
    let pr = g.is_protected && !pl.is_cell;
    if kpick(pl, j) {
        lemma_fill_pick(x1, pl.anc, pl.tree, cv, pl.interior, sh, pr, g.is_strong, s1.any_write);
        if c == WATCHED_UNKNOWN_TAG {
            lemma_cnb_unknown(s1, g, ch(n));
            assert(!kpick(pl, j));
        }
        assert(xadds(d, p, g));
    } else {
        lemma_kbook_fill_none(x1, pl.anc, pl.tree, cv, pl.interior, sh, pr, g.is_strong,
            s1.any_write);
    }
}

/// The holds of the unrolled run across an event.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xhold_step(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, ev: TEv, code: u8,
    d2: XDrv, j: int)
    requires
        cctx(a, d),
        !d.s.lost,
        no_int_ev(ev),
        xstep(ch, d, ev, code, d2),
        0 <= j < 6,
    ensures
        chold_step(d, ev, d2, j),
{
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cctx);
    lemma_cctx_get(a, d);
    lemma_tc0(a, d);
    let s = d.s;
    match ev {
        TEv::Access(p, wr) => {
            lemma_xtag_known(a, d, p);
            lemma_kaccess_keep(s, xtag(d, p), wr, j);
        },
        TEv::Dealloc(p) => {
            lemma_xtag_known(a, d, p);
            reveal(kdealloc);
            lemma_kaccess_keep(s, xtag(d, p), true, j);
        },
        TEv::Expose(p) => {
            lemma_kexpose_keep(s, xtag(d, p));
            lemma_kexpose_book(s, xtag(d, p));
            assert(d2.s == kexpose(s, xtag(d, p), true).1);
            assert(kslot(d2.s, j).chosen == kslot(d.s, j).chosen);
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_kend_chosen(s, d.tags[t as int], j);
            }
        },
        TEv::Retag(p, g) => {
            lemma_xtag_known(a, d, p);
            lemma_xhold_retag(ch, d, p, g, code, d2, j);
        },
    }
}

/// `ck0` along the unrolled run.
pub proof fn lemma_ck0_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        m <= evs.len(),
        tree_ok(evs.take(m as int)),
        tr[0].s.expose_slots == 0,
    ensures
        ck0(tr[m as int], tr[0].s.exposed_values),
        tr[m as int].s.tree_count == 0,
    decreases m,
{
    if m == 0 {
        let s0 = tr[0].s;
        assert(kinit(KState { exposed_values: false, ..s0 }, s0.tracked_object_id,
            s0.tracked_offset, s0.expose_slots));
        assert(slot_empty_fn().chosen == false) by {
            reveal(slot_empty_fn);
        }
    } else {
        let k = (m - 1) as nat;
        let cur = evs.take(m as int);
        assert(cur.drop_last() =~= evs.take(k as int));
        lemma_tree_prefix(cur);
        lemma_ck0_run(ch, evs, tr, codes, k);
        lemma_cctx_run(ch, evs, tr, codes, k);
        assert(xstep(ch, tr[k as int], evs[k as int], codes[k as int], tr[k + 1 as int]));
        assert(no_int_ev(evs[k as int]));
        lemma_ck0_step(ch, tree_run(evs.take(k as int))->Ok_0, tr[k as int], evs[k as int],
            codes[k as int], tr[m as int], tr[0].s.exposed_values);
        lemma_cctx_run(ch, evs, tr, codes, m);
        lemma_cctx_get(tree_run(evs.take(m as int))->Ok_0, tr[m as int]);
        lemma_tc0(tree_run(evs.take(m as int))->Ok_0, tr[m as int]);
    }
}

/// The holds of the unrolled run from `b` to `k`: a slot filled at `b` keeps its tag; a slot
/// filled since holds a tag created since.
pub proof fn lemma_xhold_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, b: nat, k: nat, j: int)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        b <= k <= evs.len(),
        tree_ok(evs.take(k as int)),
        tr[0].s.expose_slots == 0,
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
        lemma_xhold_run(ch, evs, tr, codes, b, m, j);
        lemma_cctx_run(ch, evs, tr, codes, m);
        lemma_ck0_run(ch, evs, tr, codes, m);
        assert(xstep(ch, tr[m as int], evs[m as int], codes[m as int], tr[m + 1 as int]));
        assert(no_int_ev(evs[m as int]));
        lemma_xhold_step(ch, tree_run(evs.take(m as int))->Ok_0, tr[m as int], evs[m as int],
            codes[m as int], tr[k as int], j);
    }
}

/// The contract run's choices: the unrolled run's for the tags its slots hold at `d`, else none.
pub open spec fn cchk(ch: spec_fn(nat) -> u8, d: XDrv) -> spec_fn(nat) -> u8 {
    |n: nat| if xany(d, n) { ch(n) } else { 6u8 }
}

/// The contract run's choices agree with the unrolled run's picks on the retags of `l..k`.
pub open spec fn cagree(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, evs: Seq<TEv>,
    tr: Seq<XDrv>, l: int, k: int) -> bool {
    forall|m: int|
        l <= m < k && #[trigger] evs[m] is Retag && xadds(tr[m], evs[m]->Retag_0, evs[m]->Retag_1)
            ==> chk(tr[m].tags.len() as nat) == cchoice(cread(tr[m].s, xtag(tr[m], evs[m]->Retag_0),
            evs[m]->Retag_1).1, xtag(tr[m], evs[m]->Retag_0), evs[m]->Retag_1, ch(
            tr[m].tags.len() as nat))
}

/// A plan that picks a slot picks one of the six.
pub proof fn lemma_cpicked(pl: KNbPlan)
    requires
        pl.picked == m6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4),
    ensures
        (pl.picked != 0u8) == (exists|j: int| 0 <= j < 6 && #[trigger] kpick(pl, j)),
{
    lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
    assert forall|j: int| 0 <= j < 6 implies ((pl.picked & #[trigger] kbit(j) != 0u8) == kpick(pl,
        j)) by {
        lemma_m6_kbit(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4, j);
    }
    if pl.picked != 0u8 {
        assert(kpick(pl, 0) || kpick(pl, 1) || kpick(pl, 2) || kpick(pl, 3) || kpick(pl, 4)
            || kpick(pl, 5)) by {
            let x = pl.picked;
            assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4)
                == 16u8 && kbit(5) == 32u8);
            assert(x < 64u8 && x != 0u8 ==> x & 1u8 != 0u8 || x & 2u8 != 0u8 || x & 4u8 != 0u8
                || x & 8u8 != 0u8 || x & 16u8 != 0u8 || x & 32u8 != 0u8) by (bit_vector);
        }
    }
    if exists|j: int| 0 <= j < 6 && #[trigger] kpick(pl, j) {
        let j = choose|j: int| 0 <= j < 6 && #[trigger] kpick(pl, j);
        lemma_kbit_nonzero(pl.picked, j);
    }
}

/// The retag at `m` of the unrolled run: the contract run's choice `cchk(ch, tr[k])` is
/// `cchoice`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cagree_at(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, k: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        m < k <= evs.len(),
        tree_ok(evs.take(k as int)),
        tr[0].s.expose_slots == 0,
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
    lemma_ck0_run(ch, evs, tr, codes, m);
    lemma_cctx_get(tree_run(evs.take(m as int))->Ok_0, d);
    assert(xstep(ch, d, evs[m as int], codes[m as int], tr[m + 1 as int]));
    assert(evs[m as int] == TEv::Retag(p, g));
    assert(no_int_ev(evs[m as int]));
    lemma_xtag_known(tree_run(evs.take(m as int))->Ok_0, d, p);
    let dn = tr[k as int];
    if pl.picked != 0u8 {
        let j = choose|j: int| 0 <= j < 6 && #[trigger] kpick(pl, j);
        lemma_xhold_retag(ch, d, p, g, codes[m as int], tr[m + 1 as int], j);
        lemma_xhold_run(ch, evs, tr, codes, m + 1, k, j);
        assert(xheld(dn, j, n));
        assert(xany(dn, n));
    } else {
        assert forall|j: int| 0 <= j < 6 implies !xheld(dn, j, n) by {
            lemma_xhold_retag(ch, d, p, g, codes[m as int], tr[m + 1 as int], j);
            lemma_xhold_run(ch, evs, tr, codes, m, k, j);
            lemma_xhold_run(ch, evs, tr, codes, m + 1, k, j);
            assert(!kpick(pl, j));
            if kslot(d.s, j).chosen {
                assert(d.hold[j] < n);
            }
        }
        assert(!xany(dn, n));
    }
}

/// `cagree` for `cchk(ch, tr[k])` on `l..k`.
pub proof fn lemma_cagree(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    l: nat, k: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        l <= k <= evs.len(),
        tree_ok(evs.take(k as int)),
        tr[0].s.expose_slots == 0,
    ensures
        cagree(ch, cchk(ch, tr[k as int]), evs, tr, l as int, k as int),
{
    assert forall|m: int|
        l <= m < k && #[trigger] evs[m] is Retag && xadds(tr[m], evs[m]->Retag_0, evs[m]->Retag_1)
        implies cchk(ch, tr[k as int])(tr[m].tags.len() as nat) == cchoice(cread(tr[m].s, xtag(
        tr[m], evs[m]->Retag_0), evs[m]->Retag_1).1, xtag(tr[m], evs[m]->Retag_0), evs[m]->Retag_1,
        ch(tr[m].tags.len() as nat)) by {
        lemma_cagree_at(ch, evs, tr, codes, m as nat, k);
    }
}

// =============================================================================================
// The contract run of a segment
// =============================================================================================

/// The step at `m` of the unrolled run and of the contract run of the segment from `l`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cseg_step(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, evs: Seq<TEv>,
    tr: Seq<XDrv>, codes: Seq<u8>, l: nat, rs: Seq<bool>, d0: XDrv, ctr: Seq<XDrv>,
    ccodes: Seq<u8>, m: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        l <= m < l + rs.len(),
        tree_ok(evs.take(m as int)),
        ctrace_at(chk, evs, l as int, rs, d0, ctr, ccodes),
        crel(tree_run(evs.take(m as int))->Ok_0, tr[m as int], ctr[m - l]),
        ccodes[m - l] == WATCHED_OK,
        cagree(ch, chk, evs, tr, l as int, m + 1 as int),
    ensures
        cev_post(tree_run(evs.take(m as int))->Ok_0, tr[m as int], ctr[m - l], evs[m as int],
            codes[m as int], tr[m + 1 as int], ctr[m - l + 1]),
{
    hide(cev_pre);
    hide(cev_post);
    hide(crel);
    hide(cctx);
    hide(xstep);
    hide(cstep);
    let a = tree_run(evs.take(m as int))->Ok_0;
    lemma_cctx_run(ch, evs, tr, codes, m);
    let q = m - l;
    assert(cstep(chk, ctr[q], evs[l + q], rs[q], ccodes[q], ctr[q + 1]));
    assert(l + q == m);
    assert(xstep(ch, tr[m as int], evs[m as int], codes[m as int], tr[m + 1 as int]));
    assert(no_int_ev(evs[m as int]));
    assert(cev_pre(ch, chk, a, tr[m as int], ctr[q], evs[m as int], rs[q], codes[m as int],
        tr[m + 1 as int], ccodes[q], ctr[q + 1])) by {
        reveal(cev_pre);
    }
    lemma_csim_step(ch, chk, a, tr[m as int], ctr[q], evs[m as int], rs[q], codes[m as int],
        tr[m + 1 as int], ccodes[q], ctr[q + 1]);
}

/// The contract run of a segment from `l`, while it reports `OK` up to `k`: the unrolled run
/// reports `OK` there too, and the two states stay related.
pub proof fn lemma_cseg(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, evs: Seq<TEv>,
    tr: Seq<XDrv>, codes: Seq<u8>, l: nat, rs: Seq<bool>, d0: XDrv, ctr: Seq<XDrv>,
    ccodes: Seq<u8>, k: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        l <= k <= l + rs.len(),
        tree_ok(evs.take(k as int)),
        ctrace_at(chk, evs, l as int, rs, d0, ctr, ccodes),
        crel(tree_run(evs.take(l as int))->Ok_0, tr[l as int], d0),
        forall|q: int| 0 <= q < k - l ==> #[trigger] ccodes[q] == WATCHED_OK,
        cagree(ch, chk, evs, tr, l as int, k as int),
    ensures
        forall|q: int| l <= q < k ==> #[trigger] codes[q] == WATCHED_OK,
        crel(tree_run(evs.take(k as int))->Ok_0, tr[k as int], ctr[k - l]),
        d0.tags.len() <= ctr[k - l].tags.len(),
        forall|q: int| 0 <= q < d0.tags.len() ==> #[trigger] ctr[k - l].tags[q] == d0.tags[q],
    decreases k - l,
{
    hide(crel);
    hide(cev_post);
    if k > l {
        let m = (k - 1) as nat;
        let cur = evs.take(k as int);
        assert(cur.drop_last() =~= evs.take(m as int));
        assert(cur.last() == evs[m as int]);
        lemma_tree_prefix(cur);
        lemma_cseg(ch, chk, evs, tr, codes, l, rs, d0, ctr, ccodes, m);
        lemma_cseg_step(ch, chk, evs, tr, codes, l, rs, d0, ctr, ccodes, m);
        reveal(cev_post);
        assert(tree_run(cur) == tree_step(tree_run(evs.take(m as int))->Ok_0, evs[m as int]));
        assert(m - l + 1 == k - l);
        let dprev = ctr[m - l];
        assert forall|q: int| 0 <= q < d0.tags.len() implies #[trigger] ctr[k - l].tags[q]
            == d0.tags[q] by {
            assert(dprev.tags[q] == d0.tags[q]);
        }
    }
}

/// The last step: at the unrolled run's report, a contract run that reported `OK` so far
/// reports too.
pub proof fn lemma_cseg_report(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, evs: Seq<TEv>,
    tr: Seq<XDrv>, codes: Seq<u8>, l: nat, rs: Seq<bool>, d0: XDrv, ctr: Seq<XDrv>,
    ccodes: Seq<u8>, m: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        l <= m < l + rs.len(),
        tree_ok(evs.take(m as int)),
        ctrace_at(chk, evs, l as int, rs, d0, ctr, ccodes),
        crel(tree_run(evs.take(l as int))->Ok_0, tr[l as int], d0),
        cagree(ch, chk, evs, tr, l as int, m + 1 as int),
        codes[m as int] != WATCHED_OK,
    ensures
        exists|q: int| 0 <= q <= m - l && #[trigger] ccodes[q] != WATCHED_OK,
{
    hide(crel);
    hide(cev_post);
    if forall|q: int| 0 <= q <= m - l ==> #[trigger] ccodes[q] == WATCHED_OK {
        lemma_cseg(ch, chk, evs, tr, codes, l, rs, d0, ctr, ccodes, m);
        lemma_cseg_step(ch, chk, evs, tr, codes, l, rs, d0, ctr, ccodes, m);
        reveal(cev_post);
    }
}

// =============================================================================================
// The head
// =============================================================================================

/// Hypothesis L2 on `b..l`: no protector end of a tag that existed at the loop's entry `b` (those
/// protectors belong to frames that outlive the loop).
pub open spec fn cl2(evs: Seq<TEv>, b: nat, l: nat) -> bool {
    forall|m: int|
        b <= m < l && #[trigger] evs[m] is EndProt ==> evs[m]->EndProt_0 >= tree_run(evs.take(
            b as int))->Ok_0.count
}

/// Hypothesis L4 at the head `l`: the tags created since the entry `b` are unprotected (the
/// protector of a call in the loop ends in the iteration of the call).
pub open spec fn cl4(evs: Seq<TEv>, b: nat, l: nat) -> bool {
    forall|q: nat|
        tree_run(evs.take(b as int))->Ok_0.count <= q < tree_run(evs.take(l as int))->Ok_0.count
            ==> !(#[trigger] tree_run(evs.take(l as int))->Ok_0.nodes[q]).protected
}

/// The contract run's start at the head `dh` (the unrolled run's state there): the head state
/// `watched_loop_head` produces from the snapshot `de.s` with the choices of `dh.s`; the tags
/// created since the entry (`nb` tags then) unknown.
pub open spec fn chead(de: XDrv, dh: XDrv, nb: nat, common: u8, writers: u8, may: u8, inits: u8) -> XDrv {
    XDrv {
        s: khv(de.s, dh.s, common, writers, may, inits),
        tags: Seq::new(
            dh.tags.len(),
            |q: int|
                if q < nb {
                    dh.tags[q]
                } else {
                    WATCHED_UNKNOWN_TAG
                },
        ),
        hold: dh.hold,
        roots: dh.roots,
    }
}

/// A slot's protector is its tag's (in the allocation's tree).
pub proof fn lemma_xsr_prot(x: WatchedSlot, n: WNode, pend: bool)
    requires
        xsr(x, n, true, pend),
    ensures
        x.protected == n.protected,
{
}

/// One slot at the head.
pub proof fn lemma_chead_v(e: WatchedSlot, x: WatchedSlot, y: WatchedSlot, live: bool, h: nat)
    requires
        e.chosen ==> kseq(x, y) && ksim(x, y) && x.chosen && live,
        !e.chosen ==> y == e,
        !e.chosen && x.chosen ==> !live && !x.protected,
    ensures
        crel_v(x, y, live, h, h),
{
}

/// Slot `j` of the unrolled run at the head `l`: filled at the entry `b` with the same tag, or
/// filled since with a tag created since, unprotected (L4).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_chead_hold(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, b: nat, l: nat, j: int)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        a5_frames(evs),
        b <= l <= evs.len(),
        tree_ok(evs.take(l as int)),
        forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK,
        tr[0].s.expose_slots == 0,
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
    lemma_xhold_run(ch, evs, tr, codes, b, l, j);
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

/// The head's state keeps the snapshot's flags.
pub proof fn lemma_khv_flags(e: KState, x: KState, common: u8, writers: u8, may: u8, inits: u8)
    ensures
        ({
            let h = khv(e, x, common, writers, may, inits);
            &&& h.lost == e.lost && h.tree_count == e.tree_count
            &&& h.expose_slots == e.expose_slots && h.exposed_values == e.exposed_values
            &&& h.cell == e.cell
        }),
{
    hide(khead_slot);
}

/// The contract run's start at the head `l` is related to the unrolled run there, and is a
/// state the head can produce (theorem 21 along runs, with L2 and L4).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_chead(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    b: nat, l: nat, common: u8, writers: u8, may: u8, inits: u8)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        a5_frames(evs),
        b <= l <= evs.len(),
        tree_ok(evs.take(l as int)),
        forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK,
        tr[0].s.expose_slots == 0,
        cl2(evs, b, l),
        cl4(evs, b, l),
        klatch(tr[l as int].s, tr[b as int].s, common, writers, may, inits),
    ensures
        ({
            let dk = chead(tr[b as int], tr[l as int], tr[b as int].tags.len() as nat, common,
                writers, may, inits);
            &&& khead_result(tr[b as int].s, dk.s)
            &&& crel(tree_run(evs.take(l as int))->Ok_0, tr[l as int], dk)
        }),
{
    hide(khv);
    hide(kseq);
    hide(ksim);
    hide(crel_v);
    hide(cctx);
    hide(khead_result);
    hide(klatch);
    let nb = tr[b as int].tags.len() as nat;
    let dc = tr[l as int];
    let dk = chead(tr[b as int], dc, nb, common, writers, may, inits);
    let e = tr[b as int].s;
    let x = dc.s;
    let hs = dk.s;
    let a = tree_run(evs.take(l as int))->Ok_0;
    lemma_tree_take_ok(evs, b as int, l as int);
    theorem_kloop_cover(ch, evs, tr, codes, b, l, common, writers, may, inits);
    lemma_ck0_run(ch, evs, tr, codes, b);
    lemma_ck0_run(ch, evs, tr, codes, l);
    lemma_cctx_run(ch, evs, tr, codes, l);
    lemma_cctx_get(a, dc);
    lemma_cctx_run(ch, evs, tr, codes, b);
    lemma_cctx_cell3(tree_run(evs.take(b as int))->Ok_0, tr[b as int]);
    lemma_khv_flags(e, x, common, writers, may, inits);
    lemma_chead_hold(ch, evs, tr, codes, b, l, 0);
    lemma_chead_hold(ch, evs, tr, codes, b, l, 1);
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
    // The slots.
    assert forall|j: int| 0 <= j < 2 implies #[trigger] crel_slot(dc, dk, j) by {
        lemma_chead_hold(ch, evs, tr, codes, b, l, j);
        let ej = kslot(e, j);
        let xj = kslot(x, j);
        let yj = kslot(hs, j);
        let h = dc.hold[j];
        let live = clive(dk, h);
        if ej.chosen {
            lemma_ccode_known(a, dc, h);
            assert(live);
        }
        if !ej.chosen && xj.chosen {
            assert(dk.tags[h as int] == WATCHED_UNKNOWN_TAG);
        }
        lemma_chead_v(ej, xj, yj, live, h);
    }
    assert forall|j: int| 2 <= j < 6 implies !(#[trigger] kslot(x, j)).chosen && !kslot(hs,
        j).chosen by {
        assert(!kslot(e, j).chosen);
        assert(kslot(hs, j) == kslot(e, j));
    }
    assert(crel_slot(dc, dk, 0) && crel_slot(dc, dk, 1));
    assert(dc.s.tree_count == 0 && hs.tree_count == 0 && !dc.s.lost && !hs.lost);
    assert(dc.s.expose_slots == 0 && hs.expose_slots == 0);
    assert(hs.exposed_values == dc.s.exposed_values);
    assert(khead_result(e, hs));
    assert(crel(a, dc, dk));
}

// =============================================================================================
// The verdict alone, and the latch
// =============================================================================================

/// The facts of `cev_pre` but the choice of a retag.
pub open spec fn cev_pre_code(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv) -> bool {
    &&& cctx(a, dc)
    &&& crel(a, dc, dk)
    &&& no_int_ev(ev)
    &&& xstep(ch, dc, ev, codec, dc2)
    &&& cstep(chk, dk, ev, rs, codek, dk2)
    &&& codek == WATCHED_OK
}

/// The contract run's step with the choices `chk2`, which differ from `chk` at most at `n`.
pub open spec fn cnext2(chk2: spec_fn(nat) -> u8, dk: XDrv, ev: TEv, rs: bool) -> XDrv {
    let dr = if rs {
        creset(dk, ev)
    } else {
        dk
    };
    if rs {
        cunreset(xnext(chk2, dr, ev).1, dk, ev)
    } else {
        xnext(chk2, dr, ev).1
    }
}

/// The contract run's verdict at an event does not depend on its choices: its `OK` gives the
/// unrolled run's.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_code(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv)
    requires
        cev_pre_code(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
    ensures
        codec == WATCHED_OK,
{
    hide(cev_post);
    hide(crel);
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
    assert(cev_pre(ch, chk2, a, dc, dk, ev, rs, codec, dc2, codek, dk3));
    lemma_csim_step(ch, chk2, a, dc, dk, ev, rs, codec, dc2, codek, dk3);
    reveal(cev_post);
}

/// The last step: at the unrolled run's report, a contract run that reported `OK` so far
/// reports too.
pub proof fn lemma_cseg_report2(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, evs: Seq<TEv>,
    tr: Seq<XDrv>, codes: Seq<u8>, l: nat, rs: Seq<bool>, d0: XDrv, ctr: Seq<XDrv>,
    ccodes: Seq<u8>, m: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        l <= m < l + rs.len(),
        tree_ok(evs.take(m as int)),
        ctrace_at(chk, evs, l as int, rs, d0, ctr, ccodes),
        crel(tree_run(evs.take(l as int))->Ok_0, tr[l as int], d0),
        cagree(ch, chk, evs, tr, l as int, m as int),
        codes[m as int] != WATCHED_OK,
    ensures
        exists|q: int| 0 <= q <= m - l && #[trigger] ccodes[q] != WATCHED_OK,
{
    hide(crel);
    hide(cctx);
    hide(xstep);
    hide(cstep);
    if forall|q: int| 0 <= q <= m - l ==> #[trigger] ccodes[q] == WATCHED_OK {
        lemma_cseg(ch, chk, evs, tr, codes, l, rs, d0, ctr, ccodes, m);
        let a = tree_run(evs.take(m as int))->Ok_0;
        lemma_cctx_run(ch, evs, tr, codes, m);
        let q = m - l;
        assert(cstep(chk, ctr[q], evs[l + q], rs[q], ccodes[q], ctr[q + 1]));
        assert(l + q == m);
        assert(xstep(ch, tr[m as int], evs[m as int], codes[m as int], tr[m + 1 as int]));
        assert(no_int_ev(evs[m as int]));
        assert(ccodes[q] == WATCHED_OK);
        lemma_csim_code(ch, chk, a, tr[m as int], ctr[q], evs[m as int], rs[q], codes[m as int],
            tr[m + 1 as int], ccodes[q], ctr[q + 1]);
    }
}

/// The latch check at the start of a contract iteration's head: the snapshot itself passes.
pub proof fn lemma_klatch_refl(e: KState, common: u8, writers: u8, may: u8, inits: u8)
    ensures
        klatch(e, e, common, writers, may, inits),
{
}

/// The contract run's latch check fails when the unrolled run's does: the slots filled at the
/// entry hold tags the contract run knows, and behave the same in both runs.
pub proof fn lemma_clatch(a: AbsState, dc: XDrv, dk: XDrv, e: KState, common: u8, writers: u8,
    may: u8, inits: u8)
    requires
        crel(a, dc, dk),
        forall|j: int|
            0 <= j < 6 && #[trigger] kslot(e, j).chosen ==> j < 2 && kslot(dc.s, j).chosen
                && clive(dk, dc.hold[j]),
        klatch(dk.s, e, common, writers, may, inits),
    ensures
        klatch(dc.s, e, common, writers, may, inits),
{
    hide(ksim);
    hide(klatch_slot);
    lemma_crel_get(a, dc, dk, 0);
    if e.w.chosen {
        assert(kslot(e, 0).chosen);
        assert(crel_slot(dc, dk, 0));
        lemma_klatch_ksim(dc.s.w, dk.s.w, e.w, common & 1 != 0, writers & 1 != 0, may & 1 != 0, inits & 1 != 0);
    } else {
        reveal(klatch_slot);
    }
    if e.t.chosen {
        assert(kslot(e, 1).chosen);
        assert(crel_slot(dc, dk, 1));
        lemma_klatch_ksim(dc.s.t, dk.s.t, e.t, common & 2 != 0, writers & 2 != 0, may & 2 != 0, inits & 2 != 0);
    } else {
        reveal(klatch_slot);
    }
    assert(!e.e1.chosen && !e.e2.chosen && !e.e3.chosen && !e.e4.chosen) by {
        assert(!kslot(e, 2).chosen);
        assert(!kslot(e, 3).chosen);
        assert(!kslot(e, 4).chosen);
        assert(!kslot(e, 5).chosen);
    }
    reveal(klatch_slot);
}

// =============================================================================================
// The loop's contract runs
// =============================================================================================

/// The heads of the loop: its entry `ls[0]` and the ends of its iterations, in order; after the
/// last come the events after the loop.
pub open spec fn cheads(evs: Seq<TEv>, ls: Seq<nat>) -> bool {
    &&& ls.len() >= 1
    &&& forall|i: int, j: int| 0 <= i < j < ls.len() ==> #[trigger] ls[i] < #[trigger] ls[j]
    &&& ls[ls.len() - 1] <= evs.len()
}

/// The loop's hypotheses: no protector end of a tag that existed at the entry (L2), and the tags
/// created in the loop unprotected at every head (L4).
pub open spec fn cloop(evs: Seq<TEv>, ls: Seq<nat>) -> bool {
    &&& cheads(evs, ls)
    &&& cl2(evs, ls[0], ls[ls.len() - 1])
    &&& forall|i: int| 0 < i < ls.len() ==> cl4(evs, ls[0], #[trigger] ls[i])
}

/// The contract run's start at the head `l` (entry `b`).
pub open spec fn chead_at(tr: Seq<XDrv>, b: nat, l: nat, common: u8, writers: u8, may: u8, inits: u8)
    -> XDrv {
    chead(tr[b as int], tr[l as int], tr[b as int].tags.len() as nat, common, writers, may, inits)
}

/// Every contract run from the head `l` over the events `l..k`, with the choices `chk` and any
/// resets, reports at an event before `k`.
pub open spec fn creports(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, b: nat, l: nat,
    k: nat, common: u8, writers: u8, may: u8, inits: u8) -> bool {
    forall|rs: Seq<bool>, ctr: Seq<XDrv>, ccodes: Seq<u8>|
        rs.len() == k - l && #[trigger] ctrace_at(chk, evs, l as int, rs, chead_at(tr, b, l,
            common, writers, may, inits), ctr, ccodes) ==> exists|q: int|
            0 <= q < k - l && #[trigger] ccodes[q] != WATCHED_OK
}

/// ... or, at `k`, fails the latch check.
pub open spec fn creports_latch(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, b: nat,
    l: nat, k: nat, common: u8, writers: u8, may: u8, inits: u8) -> bool {
    forall|rs: Seq<bool>, ctr: Seq<XDrv>, ccodes: Seq<u8>|
        rs.len() == k - l && #[trigger] ctrace_at(chk, evs, l as int, rs, chead_at(tr, b, l,
            common, writers, may, inits), ctr, ccodes) ==> (exists|q: int|
            0 <= q < k - l && #[trigger] ccodes[q] != WATCHED_OK) || !klatch(ctr[k - l].s, tr[
            b as int].s, common, writers, may, inits)
}

/// A contract run over the first `n` events is one over `evs.take(n)`.
pub proof fn lemma_ctrace_take(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, l: int, rs: Seq<bool>,
    d0: XDrv, ctr: Seq<XDrv>, ccodes: Seq<u8>, n: int)
    requires
        ctrace_at(chk, evs, l, rs, d0, ctr, ccodes),
        l + rs.len() <= n <= evs.len(),
    ensures
        ctrace_at(chk, evs.take(n), l, rs, d0, ctr, ccodes),
{
    hide(cstep);
    assert forall|k: int| 0 <= k < rs.len() implies #[trigger] cstep(chk, ctr[k], evs.take(n)[l
        + k], rs[k], ccodes[k], ctr[k + 1]) by {
        assert(evs.take(n)[l + k] == evs[l + k]);
    }
}

/// The loop's hypotheses on the first `n` events.
pub proof fn lemma_cloop_take(evs: Seq<TEv>, ls: Seq<nat>, n: nat, i: int)
    requires
        cloop(evs, ls),
        0 <= i < ls.len(),
        ls[i] <= n <= evs.len(),
    ensures
        cl2(evs.take(n as int), ls[0], ls[i]),
        cl4(evs.take(n as int), ls[0], ls[i]),
{
    let e = evs.take(n as int);
    let b = ls[0];
    assert(b <= ls[i]) by {
        if i > 0 {
            assert(ls[0] < ls[i]);
        }
    }
    assert(e.take(b as int) =~= evs.take(b as int));
    assert(e.take(ls[i] as int) =~= evs.take(ls[i] as int));
    assert forall|m: int| b <= m < ls[i] && #[trigger] e[m] is EndProt implies e[m]->EndProt_0
        >= tree_run(e.take(b as int))->Ok_0.count by {
        assert(e[m] == evs[m]);
        let last = ls[ls.len() - 1];
        assert(ls[i] <= last) by {
            if i < ls.len() - 1 {
                assert(ls[i] < ls[ls.len() - 1]);
            }
        }
    }
    if i > 0 {
        assert(cl4(evs, ls[0], ls[i]));
    }
}

/// The setting of the final theorem's cases: the instance's report at `m` (theorem 20).
pub open spec fn csetup(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, ls: Seq<nat>) -> bool {
    &&& xreport(ch, evs, tr, codes, m, d0)
    &&& d0.s.expose_slots == 0
    &&& no_int(evs)
    &&& a5_frames(evs)
    &&& tree_ok(evs.take(m as int))
    &&& cloop(evs, ls)
}

/// The facts of the instance's run on its events `evs.take(m + 1)`.
pub proof fn lemma_csetup_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, ls: Seq<nat>, l: nat)
    requires
        csetup(ch, evs, tr, codes, m, d0, ls),
        l <= m,
    ensures
        ({
            let e1 = evs.take(m as int + 1);
            &&& xtrace(ch, e1, tr, codes)
            &&& no_int(e1)
            &&& a5_frames(e1)
            &&& tree_ok(e1.take(l as int))
            &&& tree_ok(e1.take(m as int))
            &&& e1.take(l as int) == evs.take(l as int)
            &&& e1.take(m as int) == evs.take(m as int)
            &&& e1.len() == m + 1
            &&& tr[0].s.expose_slots == 0
            &&& forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK
        }),
{
    let e1 = evs.take(m as int + 1);
    lemma_a5_prefix(evs, (m + 1) as nat);
    assert(no_int(e1)) by {
        assert forall|i: int| 0 <= i < e1.len() implies #[trigger] no_int_ev(e1[i]) by {
            assert(e1[i] == evs[i]);
        }
    }
    assert(e1.take(l as int) =~= evs.take(l as int));
    assert(e1.take(m as int) =~= evs.take(m as int));
    lemma_tree_take_ok(evs, l as int, m as int);
}

/// Case: the violation is in the segment of the head `ls[i]`, and the latch checks before it
/// pass. The contract run from that head reports at the violation or before it.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ccase_report(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, ls: Seq<nat>, i: int, common: u8, writers: u8, may: u8, inits: u8)
    requires
        csetup(ch, evs, tr, codes, m, d0, ls),
        0 <= i < ls.len(),
        ls[i] <= m,
        i > 0 ==> klatch(tr[ls[i] as int].s, tr[ls[0] as int].s, common, writers, may, inits),
    ensures
        khead_result(tr[ls[0] as int].s, chead_at(tr, ls[0], ls[i], common, writers, may, inits).s),
        creports(cchk(ch, tr[m as int]), evs, tr, ls[0], ls[i], m + 1, common, writers, may, inits),
{
    hide(crel);
    hide(chead);
    hide(xtrace);
    hide(cagree);
    let e1 = evs.take(m as int + 1);
    let b = ls[0];
    let l = ls[i];
    lemma_csetup_run(ch, evs, tr, codes, m, d0, ls, l);
    lemma_cloop_take(evs, ls, (m + 1) as nat, i);
    if i == 0 {
        lemma_klatch_refl(tr[b as int].s, common, writers, may, inits);
    }
    lemma_chead(ch, e1, tr, codes, b, l, common, writers, may, inits);
    let dh = chead_at(tr, b, l, common, writers, may, inits);
    let chk = cchk(ch, tr[m as int]);
    lemma_cagree(ch, e1, tr, codes, l, m);
    assert forall|rs: Seq<bool>, ctr: Seq<XDrv>, ccodes: Seq<u8>|
        rs.len() == m + 1 - l && #[trigger] ctrace_at(chk, evs, l as int, rs, dh, ctr,
            ccodes) implies exists|q: int| 0 <= q < m + 1 - l && #[trigger] ccodes[q]
        != WATCHED_OK by {
        lemma_ctrace_take(chk, evs, l as int, rs, dh, ctr, ccodes, m + 1 as int);
        lemma_cseg_report2(ch, chk, e1, tr, codes, l, rs, dh, ctr, ccodes, m);
    }
}

/// Case: the latch check at the head `ls[j]` (before the violation) fails, and those before it
/// pass. The contract run from the head `ls[j - 1]` reports in its iteration, or fails the latch
/// check at its end.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_ccase_latch(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, ls: Seq<nat>, j: int, common: u8, writers: u8, may: u8, inits: u8)
    requires
        csetup(ch, evs, tr, codes, m, d0, ls),
        1 <= j < ls.len(),
        ls[j] <= m,
        j - 1 > 0 ==> klatch(tr[ls[j - 1] as int].s, tr[ls[0] as int].s, common, writers, may, inits),
        !klatch(tr[ls[j] as int].s, tr[ls[0] as int].s, common, writers, may, inits),
    ensures
        khead_result(tr[ls[0] as int].s, chead_at(tr, ls[0], ls[j - 1], common, writers, may, inits).s),
        creports_latch(cchk(ch, tr[ls[j] as int]), evs, tr, ls[0], ls[j - 1], ls[j], common,
            writers, may, inits),
{
    hide(crel);
    hide(chead);
    hide(xtrace);
    hide(cagree);
    hide(klatch);
    let e1 = evs.take(m as int + 1);
    let b = ls[0];
    let l = ls[j - 1];
    let k = ls[j];
    assert(l < k);
    lemma_csetup_run(ch, evs, tr, codes, m, d0, ls, k);
    lemma_csetup_run(ch, evs, tr, codes, m, d0, ls, l);
    lemma_cloop_take(evs, ls, (m + 1) as nat, j - 1);
    lemma_cloop_take(evs, ls, (m + 1) as nat, j);
    if j - 1 == 0 {
        lemma_klatch_refl(tr[b as int].s, common, writers, may, inits);
    }
    lemma_chead(ch, e1, tr, codes, b, l, common, writers, may, inits);
    let dh = chead_at(tr, b, l, common, writers, may, inits);
    let chk = cchk(ch, tr[k as int]);
    lemma_cagree(ch, e1, tr, codes, l, k);
    let e = tr[b as int].s;
    lemma_tree_take_ok(e1, b as int, k as int);
    lemma_ck0_run(ch, e1, tr, codes, b);
    lemma_cctx_run(ch, e1, tr, codes, l);
    lemma_cctx_get(tree_run(e1.take(l as int))->Ok_0, tr[l as int]);
    assert forall|rs: Seq<bool>, ctr: Seq<XDrv>, ccodes: Seq<u8>|
        rs.len() == k - l && #[trigger] ctrace_at(chk, evs, l as int, rs, dh, ctr, ccodes) implies (
        exists|q: int| 0 <= q < k - l && #[trigger] ccodes[q] != WATCHED_OK) || !klatch(ctr[k
        - l].s, e, common, writers, may, inits) by {
        if forall|q: int| 0 <= q < k - l ==> #[trigger] ccodes[q] == WATCHED_OK {
            lemma_ctrace_take(chk, evs, l as int, rs, dh, ctr, ccodes, m + 1 as int);
            lemma_cseg(ch, chk, e1, tr, codes, l, rs, dh, ctr, ccodes, k);
            let dend = ctr[k - l];
            let ak = tree_run(e1.take(k as int))->Ok_0;
            assert forall|jj: int|
                0 <= jj < 6 && #[trigger] kslot(e, jj).chosen implies jj < 2 && kslot(
                tr[k as int].s, jj).chosen && clive(dend, tr[k as int].hold[jj]) by {
                lemma_chead_hold(ch, e1, tr, codes, b, k, jj);
                let h = tr[k as int].hold[jj];
                assert(h < tr[b as int].tags.len());
                lemma_xhold_run(ch, e1, tr, codes, b, l, jj);
                assert(tr[l as int].hold[jj] == tr[b as int].hold[jj]);
                lemma_chead_hold(ch, e1, tr, codes, b, l, jj);
                lemma_ccode_known(tree_run(e1.take(l as int))->Ok_0, tr[l as int], h);
                reveal(chead);
                assert(dh.tags[h as int] == tr[l as int].tags[h as int]);
                assert(dend.tags[h as int] == dh.tags[h as int]);
            }
            if klatch(dend.s, e, common, writers, may, inits) {
                lemma_clatch(ak, tr[k as int], dend, e, common, writers, may, inits);
            }
        }
    }
}

/// The segment of the loop that contains event `m`.
pub proof fn lemma_cfind_seg(ls: Seq<nat>, m: nat, i: int) -> (r: int)
    requires
        forall|a: int, b: int| 0 <= a < b < ls.len() ==> #[trigger] ls[a] < #[trigger] ls[b],
        0 <= i < ls.len(),
        ls[i] <= m,
    ensures
        i <= r < ls.len(),
        ls[r] <= m,
        r + 1 == ls.len() || m < ls[r + 1],
    decreases ls.len() - i,
{
    if i + 1 == ls.len() || m < ls[i + 1] {
        i
    } else {
        lemma_cfind_seg(ls, m, i + 1)
    }
}

/// The first latch check among the heads `ls[j..=i]` that fails, if any.
pub proof fn lemma_cfirst_fail(tr: Seq<XDrv>, ls: Seq<nat>, i: int, j: int, common: u8,
    writers: u8, may: u8, inits: u8) -> (r: Option<int>)
    requires
        1 <= j <= i + 1,
        i < ls.len(),
        forall|jj: int| 1 <= jj < j ==> klatch(tr[#[trigger] ls[jj] as int].s, tr[ls[0] as int].s,
            common, writers, may, inits),
    ensures
        r is None ==> forall|jj: int| 1 <= jj <= i ==> klatch(tr[#[trigger] ls[jj] as int].s,
            tr[ls[0] as int].s, common, writers, may, inits),
        r is Some ==> 1 <= r->Some_0 <= i && !klatch(tr[ls[r->Some_0] as int].s, tr[ls[0] as int].s,
            common, writers, may, inits) && forall|jj: int| 1 <= jj < r->Some_0 ==> klatch(tr[
            #[trigger] ls[jj] as int].s, tr[ls[0] as int].s, common, writers, may, inits),
    decreases i + 1 - j,
{
    if j > i {
        None
    } else if !klatch(tr[ls[j] as int].s, tr[ls[0] as int].s, common, writers, may, inits) {
        Some(j)
    } else {
        lemma_cfirst_fail(tr, ls, i, j + 1, common, writers, may, inits)
    }
}

// ---------------------------------------------------------------------------------------------
// Contract runs exist
// ---------------------------------------------------------------------------------------------

/// The contract run's next verdict and state.
pub open spec fn cnext_st(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool) -> (u8, XDrv) {
    let dr = if rs {
        creset(d, ev)
    } else {
        d
    };
    (xnext(chk, dr, ev).0, if rs {
        cunreset(xnext(chk, dr, ev).1, d, ev)
    } else {
        xnext(chk, dr, ev).1
    })
}

/// The contract run's state after `n` events of `evs[l..]`.
pub open spec fn crun_st(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, l: int, rs: Seq<bool>, d0: XDrv,
    n: nat) -> XDrv
    decreases n,
{
    if n == 0 {
        d0
    } else {
        cnext_st(chk, crun_st(chk, evs, l, rs, d0, (n - 1) as nat), evs[l + n - 1], rs[n - 1]).1
    }
}

/// Without exposure slots every exposure is feasible, and a step keeps none.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnext_st(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool)
    requires
        d.s.expose_slots == 0,
    ensures
        cstep(chk, d, ev, rs, cnext_st(chk, d, ev, rs).0, cnext_st(chk, d, ev, rs).1),
        cnext_st(chk, d, ev, rs).1.s.expose_slots == 0,
{
    hide(kaccess);
    hide(kdealloc);
    hide(kend);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    let dr = if rs {
        creset(d, ev)
    } else {
        d
    };
    assert(dr.s == d.s);
    match ev {
        TEv::Access(p, wr) => lemma_kaccess_kshape(dr.s, xtag(dr, p), wr, true),
        TEv::Dealloc(p) => lemma_kdealloc_kshape(dr.s, xtag(dr, p), true),
        TEv::EndProt(t) => {
            if t < dr.tags.len() {
                lemma_kend_kshape(dr.s, dr.tags[t as int]);
            }
        },
        TEv::Expose(p) => {},
        TEv::Retag(p, g) => {
            let tag = xtag(dr, p);
            let rd = g.covers && !new_is_cell(g);
            let n = dr.tags.len() as nat;
            let s1 = if rd {
                kaccess(dr.s, tag, false, true).1
            } else {
                dr.s
            };
            if rd {
                lemma_kaccess_kshape(dr.s, tag, false, true);
            }
            let d1 = XDrv { s: s1, ..dr };
            lemma_xnb_state(d1, p, g, chk(n), 0);
        },
    }
}

/// A contract run exists for any resets (without exposure slots).
pub proof fn lemma_crun_exists(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, l: int, rs: Seq<bool>,
    d0: XDrv)
    requires
        d0.s.expose_slots == 0,
        0 <= l,
        l + rs.len() <= evs.len(),
    ensures
        exists|ctr: Seq<XDrv>, ccodes: Seq<u8>| ctrace_at(chk, evs, l, rs, d0, ctr, ccodes),
{
    hide(cstep);
    let ctr = Seq::new((rs.len() + 1) as nat, |k: int| crun_st(chk, evs, l, rs, d0, k as nat));
    let ccodes = Seq::new(rs.len() as nat, |k: int| cnext_st(chk, crun_st(chk, evs, l, rs, d0,
        k as nat), evs[l + k], rs[k]).0);
    assert forall|k: int| 0 <= k <= rs.len() implies (#[trigger] crun_st(chk, evs, l, rs, d0,
        k as nat)).s.expose_slots == 0 by {
        lemma_crun_slots(chk, evs, l, rs, d0, k as nat);
    }
    assert forall|k: int| 0 <= k < rs.len() implies #[trigger] cstep(chk, ctr[k], evs[l + k],
        rs[k], ccodes[k], ctr[k + 1]) by {
        let d = crun_st(chk, evs, l, rs, d0, k as nat);
        lemma_crun_slots(chk, evs, l, rs, d0, k as nat);
        lemma_cnext_st(chk, d, evs[l + k], rs[k]);
        assert(ctr[k + 1] == crun_st(chk, evs, l, rs, d0, (k + 1) as nat));
        assert(l + (k + 1) - 1 == l + k);
    }
    assert(ctrace_at(chk, evs, l, rs, d0, ctr, ccodes));
}

/// The contract run keeps no exposure slot.
pub proof fn lemma_crun_slots(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, l: int, rs: Seq<bool>,
    d0: XDrv, n: nat)
    requires
        d0.s.expose_slots == 0,
    ensures
        crun_st(chk, evs, l, rs, d0, n).s.expose_slots == 0,
    decreases n,
{
    if n > 0 {
        lemma_crun_slots(chk, evs, l, rs, d0, (n - 1) as nat);
        lemma_cnext_st(chk, crun_st(chk, evs, l, rs, d0, (n - 1) as nat), evs[l + n - 1], rs[n
            - 1]);
    }
}

/// For every resets of the events `l..k`, a contract run from the head `l` exists.
pub open spec fn cexists(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, b: nat, l: nat,
    k: nat, common: u8, writers: u8, may: u8, inits: u8) -> bool {
    forall|rs: Seq<bool>|
        rs.len() == k - l ==> exists|ctr: Seq<XDrv>, ccodes: Seq<u8>|
            #[trigger] ctrace_at(chk, evs, l as int, rs, chead_at(tr, b, l, common, writers, may, inits),
                ctr, ccodes)
}

/// Contract runs from a head exist.
pub proof fn lemma_cexists(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, b: nat, l: nat,
    k: nat, common: u8, writers: u8, may: u8, inits: u8)
    requires
        tr[b as int].s.expose_slots == 0,
        l <= k <= evs.len(),
    ensures
        cexists(chk, evs, tr, b, l, k, common, writers, may, inits),
{
    let dh = chead_at(tr, b, l, common, writers, may, inits);
    lemma_khv_flags(tr[b as int].s, tr[l as int].s, common, writers, may, inits);
    assert forall|rs: Seq<bool>| rs.len() == k - l implies exists|ctr: Seq<XDrv>, ccodes: Seq<u8>|
        #[trigger] ctrace_at(chk, evs, l as int, rs, dh, ctr, ccodes) by {
        lemma_crun_exists(chk, evs, l as int, rs, dh);
    }
}

/// The contract runs of the loop catch the unrolled run's report at `m`: it is before the loop
/// (the contract check runs those events unchanged); or the contract run from the head of its
/// segment reports at it or before it; or the contract run of an earlier iteration reports in
/// that iteration or fails the latch check at its end.
pub open spec fn ccaught(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, m: nat,
    ls: Seq<nat>, common: u8, writers: u8, may: u8, inits: u8) -> bool {
    let b = ls[0];
    ||| m < b
    ||| exists|i: int|
        0 <= i < ls.len() && ls[i] <= m && (i + 1 == ls.len() || m < ls[i + 1]) && khead_result(
            tr[b as int].s, chead_at(tr, b, ls[i], common, writers, may, inits).s) && #[trigger] creports(
            cchk(ch, tr[m as int]), evs, tr, b, ls[i], m + 1, common, writers, may, inits) && cexists(
            cchk(ch, tr[m as int]), evs, tr, b, ls[i], m + 1, common, writers, may, inits)
    ||| exists|i: int|
        0 <= i && i + 1 < ls.len() && ls[i + 1] <= m && khead_result(tr[b as int].s, chead_at(
            tr, b, ls[i], common, writers, may, inits).s) && #[trigger] creports_latch(cchk(ch, tr[ls[i
            + 1] as int]), evs, tr, b, ls[i], ls[i + 1], common, writers, may, inits) && cexists(cchk(ch,
            tr[ls[i + 1] as int]), evs, tr, b, ls[i], ls[i + 1], common, writers, may, inits)
}

/// Theorem 22 (loop contracts, `k = 0`). Take a run of events without pointers created from
/// integers, that follows Kani's frames (A5), which the tree accepts up to its last event and
/// rejects at its last event, through a loop with heads `ls` (the entry and the ends of its
/// iterations) that ends no protector of a tag older than the loop (L2) and in which the tags an
/// iteration creates are unprotected at the next head (L4). Then for any start of the code
/// without exposure slots, and any roots of the loop, some instance reports at an event `m`
/// (theorem 20), and Kani's contract check catches it: before the loop the check runs the same
/// events; otherwise the head can produce the state of theorem 21 at the head of `m`'s
/// iteration, or of the iteration whose latch check fails first, and every contract run from it,
/// whatever pointers it resets, reports at `m` or before, or fails that latch check.
pub proof fn theorem_kcontract(evs: Seq<TEv>, d0: XDrv, ls: Seq<nat>, common: u8, writers: u8,
    may: u8, inits: u8)
    requires
        xinit(d0),
        d0.s.expose_slots == 0,
        no_int(evs),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
        cloop(evs, ls),
    ensures
        exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
            #[trigger] xreport(ch, evs, tr, codes, m, d0) && ccaught(ch, evs, tr, m, ls, common,
                writers, may, inits),
{
    hide(creports);
    hide(creports_latch);
    hide(chead_at);
    hide(xreport);
    theorem_kcomplete_noexp(evs, d0);
    let (ch, tr, codes, m) = choose|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
        #[trigger] xreport_noexp(ch, evs, tr, codes, m, d0);
    assert(xreport(ch, evs, tr, codes, m, d0));
    let kk = (evs.len() - 1) as int;
    assert(m < evs.len()) by {
        reveal(xreport);
    }
    assert(evs.drop_last() =~= evs.take(kk));
    lemma_tree_take_ok(evs, m as int, kk);
    assert(csetup(ch, evs, tr, codes, m, d0, ls));
    let b = ls[0];
    if m >= b {
        lemma_csetup_run(ch, evs, tr, codes, m, d0, ls, b);
        lemma_ck0_run(ch, evs.take(m as int + 1), tr, codes, b);
        let i = lemma_cfind_seg(ls, m, 0);
        let r = lemma_cfirst_fail(tr, ls, i, 1, common, writers, may, inits);
        match r {
            None => {
                lemma_ccase_report(ch, evs, tr, codes, m, d0, ls, i, common, writers, may, inits);
                lemma_cexists(cchk(ch, tr[m as int]), evs, tr, b, ls[i], m + 1, common, writers,
                    may, inits);
            },
            Some(j) => {
                assert(ls[j] <= ls[i]) by {
                    if j < i {
                        assert(ls[j] < ls[i]);
                    }
                }
                lemma_ccase_latch(ch, evs, tr, codes, m, d0, ls, j, common, writers, may, inits);
                lemma_cexists(cchk(ch, tr[ls[j] as int]), evs, tr, b, ls[j - 1], ls[j], common,
                    writers, may, inits);
                assert(0 <= j - 1 && j - 1 + 1 < ls.len() && ls[j - 1 + 1] <= m);
            },
        }
    }
    assert(ccaught(ch, evs, tr, m, ls, common, writers, may, inits));
}

} // verus!
