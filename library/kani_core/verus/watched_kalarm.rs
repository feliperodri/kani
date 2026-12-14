// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Part E, phase 3: no false alarm in runs with
//! pointers created from integers. On a run the tree accepts, the code (for any choice of the
//! slots) reports no undefined behavior: its verdicts are `WATCHED_OK` until it gives up
//! (`kgiveup`, the fail-closed codes).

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
use crate::watched_kcompose::{lemma_kapply_shape, kpick, lemma_m6_bit6, lemma_kend_parts};
use crate::watched_kloopr::lemma_kexpose_cp;

verus! {

// =============================================================================================
// Empty slots are not protected
// =============================================================================================

/// A slot that is not filled is not protected (a deallocation reads `W`'s flags whether or not
/// it is filled).
pub open spec fn kpe(x: WatchedSlot) -> bool {
    x.chosen || !x.protected
}

pub open spec fn xempty(s: KState) -> bool {
    kpe(s.w) && kpe(s.t) && kpe(s.e1) && kpe(s.e2) && kpe(s.e3) && kpe(s.e4)
}

pub proof fn lemma_xempty_apply(s: KState, l: u8, f: u8, wr: bool)
    requires
        xempty(s),
    ensures
        xempty(kapply(s, l, f, wr).1),
{
    hide(step_fn);
    hide(check_fn);
    hide(kapply);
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

pub proof fn lemma_xempty_wild(s: KState, wr: bool, own: u8, older: u8, has_older: bool,
    local0: u8, foreign0: u8)
    requires
        xempty(s),
    ensures
        xempty(kwild(s, wr, own, older, has_older, local0, foreign0).1),
{
    hide(kapply);
    hide(kwild_pre);
    hide(kwild_local);
    hide(kwild_foreign);
    hide(kkept);
    hide(kcands);
    let pre = kwild_pre(s, wr, own, older, has_older);
    let go = pre == WATCHED_OK;
    let gom: u8 = if go { 0xFFu8 } else { 0u8 };
    lemma_xempty_apply(s, (local0 | kwild_local(s, wr, own)) & gom, (foreign0 | kwild_foreign(s,
        wr, own, older, has_older)) & gom, wr && go);
}

pub proof fn lemma_xempty_access(s: KState, tag: u8, wr: bool)
    requires
        xempty(s),
    ensures
        xempty(kaccess(s, tag, wr, true).1),
{
    hide(kapply);
    hide(kwild);
    lemma_klost(s);
    let known = tag <= 0xCD;
    let mask = if known { 63u8 } else { 0u8 };
    let below = kbelow(tag);
    lemma_xempty_apply(s, below, !below & mask, wr);
    if s.tree_count != 0 && known && ktree_of(s, tag) != 0 {
        let tree = ktree_of(s, tag);
        let own = ktree_slots(s, tree);
        let older = if tree < 14 { s.tree_older[tree as int] } else { 0u8 };
        lemma_xempty_wild(s, wr, own, older, true, below, own & !below);
    }
    lemma_xempty_wild(s, wr, 0, 0, false, 0, 0);
}

pub proof fn lemma_xempty_end(s: KState, tag: u8)
    requires
        xempty(s),
    ensures
        xempty(kend(s, tag).1),
{
    hide(kapply);
    hide(kend_plan);
    hide(kend_acc);
    hide(kskip_slot);
    hide(kunprotect);
    lemma_klost(s);
    if s.lost {
        return;
    }
    lemma_kend_parts(s, tag);
    let p = kend_plan(s, tag);
    let s1 = kend_skip(s, tag);
    lemma_kend_skip_kshape(s, tag);
    reveal(kskip_slot);
    assert(xempty(s1));
    let a = kend_acc(s, s1, tag);
    lemma_xempty_apply(s1, a.local, a.foreign, a.go && a.is_write);
    reveal(kunprotect);
}

pub proof fn lemma_xempty_expose(s: KState, tag: u8, trk: bool)
    requires
        xempty(s),
    ensures
        xempty(kexpose(s, tag, trk).1),
{
    hide(kexpose);
    lemma_kexpose_cp(s, tag, trk);
}

pub proof fn lemma_xempty_nb(s: KState, parent: u8, in_object: bool, covers: bool, in_cell: bool,
    freeze: bool, is_shared: bool, is_protected: bool, is_strong: bool, choice: u8, may_wild: bool)
    requires
        xempty(s),
    ensures
        xempty(knb_state(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            is_strong, choice, may_wild)),
{
    hide(knb_plan);
    reveal(fill_fn);
}

pub proof fn lemma_xempty_step(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv, code: u8, d2: XDrv)
    requires
        xempty(d.s),
        xstep(ch, d, ev, code, d2),
    ensures
        xempty(d2.s),
{
    hide(kaccess);
    hide(kend);
    hide(kexpose);
    hide(knb_state);
    match ev {
        TEv::Access(p, wr) => lemma_xempty_access(d.s, xtag(d, p), wr),
        TEv::Dealloc(p) => lemma_xempty_access(d.s, xtag(d, p), true),
        TEv::Expose(p) => lemma_xempty_expose(d.s, xtag(d, p), true),
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_xempty_end(d.s, d.tags[t as int]);
            }
        },
        TEv::Retag(p, g) => {
            let tag = xtag(d, p);
            let s1 = if g.covers && !new_is_cell(g) {
                lemma_xempty_access(d.s, tag, false);
                kaccess(d.s, tag, false, true).1
            } else {
                d.s
            };
            let n = d.tags.len() as nat;
            lemma_xempty_nb(s1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, g.is_strong, ch(n), true);
        },
    }
}

/// Every state of a run has its empty slots unprotected.
pub proof fn theorem_xempty(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    k: nat)
    requires
        xtrace(ch, evs, tr, codes),
        k <= evs.len(),
    ensures
        xempty(tr[k as int].s),
    decreases k,
{
    if k > 0 {
        theorem_xempty(ch, evs, tr, codes, (k - 1) as nat);
        let j = (k - 1) as int;
        assert(xstep(ch, tr[j], evs[j], codes[j], tr[j + 1]));
        assert(j + 1 == k as int);
        lemma_xempty_step(ch, tr[j], evs[j], codes[j], tr[k as int]);
    }
}

// =============================================================================================
// The verdicts
// =============================================================================================

pub proof fn lemma_kwild_pre_cases(s: KState, wr: bool, own: u8, older: u8, has_older: bool)
    ensures
        ({
            let pre = kwild_pre(s, wr, own, older, has_older);
            &&& pre == WATCHED_OK || pre == WATCHED_NOT_EXPOSED || pre
                == WATCHED_UNKNOWN_MANY_EXPOSED || pre == WATCHED_UNKNOWN_WILDCARD
            &&& pre == WATCHED_OK || pre == WATCHED_NOT_EXPOSED ==> !s.many_exposed
                && kmaybe_disabled(s) & kexposed(s) & !own == 0u8
        }),
{
    hide(kcands);
    hide(kpaths_all);
}

pub proof fn lemma_kwild_code(s: KState, wr: bool, own: u8, older: u8, has_older: bool,
    local0: u8, foreign0: u8)
    ensures
        ({
            let pre = kwild_pre(s, wr, own, older, has_older);
            let lm = local0 | kwild_local(s, wr, own);
            let fm = foreign0 | kwild_foreign(s, wr, own, older, has_older);
            let c = kwild(s, wr, own, older, has_older, local0, foreign0).0;
            &&& pre != WATCHED_OK ==> c == pre
            &&& pre == WATCHED_OK && kapply(s, lm, fm, wr).0 == WATCHED_OK ==> c == WATCHED_OK || c
                == WATCHED_UNKNOWN_WILDCARD
            &&& pre == WATCHED_OK && kapply(s, lm, fm, wr).0 != WATCHED_OK ==> c == kapply(s, lm,
                fm, wr).0
        }),
{
    hide(kapply);
    hide(kwild_pre);
    hide(kwild_local);
    hide(kwild_foreign);
    hide(kkeep);
    hide(kkept);
    hide(kcands);
    let lm = local0 | kwild_local(s, wr, own);
    let fm = foreign0 | kwild_foreign(s, wr, own, older, has_older);
    assert(lm & 0xFFu8 == lm && fm & 0xFFu8 == fm) by (bit_vector);
}

/// An access through a pointer created from an integer that the tree accepts.
pub proof fn lemma_xcode_access_int(a: AbsState, d: XDrv, wr: bool)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        tree_access(a, TPtr::Int, wr) is Ok,
    ensures
        kaccess(d.s, WATCHED_EXPOSED_TAG, wr, true).0 == WATCHED_OK || kgiveup(
            kaccess(d.s, WATCHED_EXPOSED_TAG, wr, true).0,
        ),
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
        reveal(kaccess);
    } else {
        let pre = kwild_pre(s, wr, 0u8, 0u8, false);
        lemma_kwild_pre_cases(s, wr, 0u8, 0u8, false);
        lemma_kwild_code(s, wr, 0u8, 0u8, false, 0u8, 0u8);
        if pre == WATCHED_OK || pre == WATCHED_NOT_EXPOSED {
            lemma_xcand_from_prel(a, d, 0u8, wr);
            assert(xdec_pre(a, d, 0u8, wr));
            lemma_tree_wild_ok(a, None, wr);
            theorem_kwild(a, d, 0u8, wr);
            assert(pre == WATCHED_OK);
            let w = wild_access(a, ISet::empty(), None, wr);
            lemma_xstr_get(a, d);
            lemma_sep_wild(a, ISet::empty(), None, wr, w.1, w.2);
            let lm = 0u8 | kwild_local(s, wr, 0u8);
            let fm = 0u8 | kwild_foreign(s, wr, 0u8, 0u8, false);
            assert forall|j: int| 0 <= j < 6 implies #[trigger] xmasks_j(a, d, w.1, w.2, lm, fm,
                0u8, j) by {
                lemma_xmasks_wild_int(a, d, wr, j);
            }
            lemma_xprel_apply(a, d, 0u8, w.1, w.2, wr, lm, fm, 0u8, false);
        }
    }
}

/// An access through a tag of wildcard tree that the tree accepts.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_xcode_access_wtag(a: AbsState, d: XDrv, e: nat, wr: bool)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        e < a.count,
        d.tags[e as int] <= 0xCDu8,
        d.s.tree_count != 0,
        ktree_of(d.s, d.tags[e as int]) != 0,
        tree_access(a, TPtr::Tag(e), wr) is Ok,
    ensures
        kaccess(d.s, d.tags[e as int], wr, true).0 == WATCHED_OK || kgiveup(
            kaccess(d.s, d.tags[e as int], wr, true).0,
        ),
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
    if s.lost {
    } else if s.unknown_exposed {
        reveal(kaccess);
    } else {
        lemma_xstr_get(a, d);
        assert(xtag_ok(a, d, e));
        let t = ktree_of(s, c);
        assert(1 <= t <= s.tree_count);
        let own = ktree_slots(s, t);
        let older = s.tree_older[t as int];
        assert(own == xown(d, t) && older == xolder(d, t));
        let bl = kbelow(c);
        let pre = kwild_pre(s, wr, own, older, true);
        lemma_kwild_pre_cases(s, wr, own, older, true);
        lemma_kwild_code(s, wr, own, older, true, bl, own & !bl);
        if pre == WATCHED_OK || pre == WATCHED_NOT_EXPOSED {
            lemma_xcand_from_prel(a, d, own, wr);
            assert(xdec_pre(a, d, t, wr));
            let x = eff(a, e);
            lemma_main_sets(a, e, e);
            assert(!a.nodes[x].main);
            assert(tree_access(a, TPtr::Tag(e), wr) == tree_wild(a, Some(x), wr));
            lemma_tree_wild_ok(a, Some(x), wr);
            lemma_lowest_root(a, d, x, t);
            let r = d.roots[t as int];
            let ownset = tree_set(a, r);
            assert(ownset == xown_set(a, d, t) && Some(r) == xroot(d, t));
            theorem_kwild(a, d, t, wr);
            assert(pre == WATCHED_OK);
            let w = wild_access(a, ownset, Some(r), wr);
            let ls = wild_src_sets(a, x, w.1, w.2);
            lemma_lowest(a, x);
            assert forall|tt: nat| #[trigger] ownset.contains(tt) implies tt < a.count
                && !a.nodes[tt].main by {
                lemma_ti_pair(a, tt, r);
                lemma_ti_pair(a, x, r);
            }
            assert forall|tt: nat| mtag(a, tt) implies (#[trigger] ls.0.contains(tt))
                == w.1.contains(tt) by {
                if local_set(a, x).contains(tt) {
                    lemma_ti_pair(a, x, tt);
                }
            }
            assert forall|tt: nat| mtag(a, tt) implies (#[trigger] ls.1.contains(tt))
                == w.2.contains(tt) by {
                if ownset.contains(tt) {
                    lemma_ti_pair(a, tt, r);
                    lemma_ti_pair(a, x, r);
                }
            }
            lemma_sep_wild(a, ownset, Some(r), wr, ls.0, ls.1);
            let lm = bl | kwild_local(s, wr, own);
            let fm = (own & !bl) | kwild_foreign(s, wr, own, older, true);
            assert forall|j: int| 0 <= j < 6 implies #[trigger] xmasks_j(a, d, ls.0, ls.1, lm, fm,
                bl, j) by {
                lemma_xmasks_wild_tag(a, d, e, t, wr, j);
            }
            lemma_xprel_apply(a, d, 0u8, ls.0, ls.1, wr, lm, fm, bl, false);
        }
    }
}

/// An access the tree accepts.
pub proof fn lemma_xcode_access(a: AbsState, d: XDrv, p: TPtr, wr: bool)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        tree_access(a, p, wr) is Ok,
    ensures
        kaccess(d.s, xtag(d, p), wr, true).0 == WATCHED_OK || kgiveup(
            kaccess(d.s, xtag(d, p), wr, true).0,
        ),
{
    hide(kaccess);
    hide(tree_access);
    lemma_klost(d.s);
    if d.s.lost {
        return;
    }
    lemma_xstr_get(a, d);
    match p {
        TPtr::Int => {
            lemma_xcode_access_int(a, d, wr);
        },
        TPtr::Tag(e) => {
            reveal(tree_access);
            assert(e < a.count);
            assert(xtag_ok(a, d, e));
            let c = d.tags[e as int];
            if c == WATCHED_UNKNOWN_TAG {
                reveal(kaccess);
            } else if d.s.tree_count == 0 || ktree_of(d.s, c) == 0 {
                lemma_xprel_access_main(a, d, e, wr);
            } else {
                lemma_xcode_access_wtag(a, d, e, wr);
            }
        },
        TPtr::Unknown => {
            reveal(tree_access);
        },
    }
}

/// A deallocation the tree accepts.
pub proof fn lemma_xcode_dealloc(a: AbsState, d: XDrv, p: TPtr)
    requires
        xrel(a, d),
        xprel(a, d, 0u8),
        xempty(d.s),
        tree_dealloc(a, p) is Ok,
    ensures
        kdealloc(d.s, xtag(d, p), true).0 == WATCHED_OK || kgiveup(
            kdealloc(d.s, xtag(d, p), true).0,
        ),
{
    hide(kaccess);
    hide(tree_access);
    lemma_klost(d.s);
    if d.s.lost {
        return;
    }
    assert(tree_access(a, p, true) is Ok);
    let m = tree_access(a, p, true)->Ok_0;
    assert(!strong_ub(m));
    lemma_xcode_access(a, d, p, true);
    let r = kaccess(d.s, xtag(d, p), true, true);
    if r.0 == WATCHED_OK {
        lemma_xprel_access(a, d, p, true);
        lemma_xempty_access(d.s, xtag(d, p), true);
        let d2 = XDrv { s: r.1, ..d };
        if r.1.w.protected && r.1.w.strong && r.1.w.initialized {
            assert(kslot(r.1, 0).chosen);
            lemma_kaccess_kshape(d.s, xtag(d, p), true, true);
            lemma_kshape_j(d.s, r.1, 0);
            lemma_xstr_get(a, d);
            assert(xslot_ok(a, d, 0));
            let h = d.hold[0];
            lemma_access_place(a, p, true);
            assert(same_place(m.nodes[h], a.nodes[h]));
            lemma_xprel_get(m, d2, 0u8);
            assert(xperm_j(m, d2, 0u8, 0));
            assert(m.nodes[h].protected && m.nodes[h].strong && m.nodes[h].initialized
                && !m.nodes[h].cell);
            assert(strong_ub(m));
        }
    }
}

/// One event the tree accepts: the code reports `WATCHED_OK` or gives up.
#[verifier::spinoff_prover]
pub proof fn lemma_xcode_step(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, pend: u8, ev: TEv,
    code: u8, d2: XDrv)
    requires
        xrel(a, d),
        xprel(a, d, pend),
        xempty(d.s),
        fact1(a),
        fact2(a),
        fact3(a),
        xstep(ch, d, ev, code, d2),
        tree_step(a, ev) is Ok,
        !(ev is EndProt) ==> pend == 0u8,
    ensures
        code == WATCHED_OK || kgiveup(code),
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(kexpose);
    hide(knb_state);
    hide(tree_access);
    lemma_xstr_get(a, d);
    match ev {
        TEv::Access(p, wr) => {
            lemma_xcode_access(a, d, p, wr);
        },
        TEv::Dealloc(p) => {
            lemma_xcode_dealloc(a, d, p);
        },
        TEv::Expose(p) => {},
        TEv::EndProt(t) => {
            if t < d.tags.len() && !kgiveup(code) {
                let pend2 = lemma_xprel_end(a, d, pend, t);
            }
        },
        TEv::Retag(p, g) => {
            if g.covers && !new_is_cell(g) {
                assert(tree_access(a, p, false) is Ok);
                lemma_xcode_access(a, d, p, false);
            }
        },
    }
}

/// Theorem 18 (no false alarm, with pointers created from integers). Take any run of the code
/// (any choices of the slots), on events with pointers created from integers that follow
/// Kani's frames (A5), and an event `k` such that the tree accepts the run up to and including
/// event `k` and the code reported nothing before it. Then the code reports nothing at event `k`
/// either, or gives up (a fail-closed code): it never reports undefined behavior the tree does
/// not see.
pub proof fn theorem_kno_false_alarm(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, k: nat)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        k < evs.len(),
        tree_ok(evs.take((k + 1) as int)),
        forall|m: int| 0 <= m < k ==> #[trigger] codes[m] == WATCHED_OK,
    ensures
        codes[k as int] == WATCHED_OK || kgiveup(codes[k as int]),
{
    let cur = evs.take((k + 1) as int);
    let pre = evs.take(k as int);
    assert(cur.drop_last() =~= pre);
    assert(cur.last() == evs[k as int]);
    lemma_tree_prefix(cur);
    let pend = theorem_kperm(ch, evs, tr, codes, k);
    theorem_kstruct(ch, evs, tr, codes, k);
    theorem_xempty(ch, evs, tr, codes, k);
    let a = tree_run(pre)->Ok_0;
    theorem_facts(pre);
    theorem_fact3(pre);
    assert(xstep(ch, tr[k as int], evs[k as int], codes[k as int], tr[(k + 1) as int]));
    assert(tree_step(a, evs[k as int]) is Ok);
    if !(evs[k as int] is EndProt) {
        lemma_xpend_zero(evs, tr, k as int, pend);
    }
    lemma_xcode_step(ch, a, tr[k as int], pend, evs[k as int], codes[k as int], tr[(k + 1) as int]);
}

// =============================================================================================
// The order of the protector ends of one return (`noexp`)
// =============================================================================================

/// A protector end that writes is local only to Active tags of the allocation's tree: the
/// ended tag is protected and Active, so its ancestors are Active (`ti`'s `anc_ok`). So the
/// conflict a skipped read end gives a protected Reserved tag is never seen by a write end
/// before the tag's own end, in whatever order the ends of one return come; the theorems above
/// use no order.
pub proof fn lemma_write_end_ancestors(a: AbsState, p: nat, w: nat)
    requires
        ti(a),
        p < a.count,
        end_cond(a.nodes[p]),
        a.nodes[p].perm == Perm::Active,
        a.nodes[p].ancestors.contains(w),
        !a.nodes[w].cell,
    ensures
        a.nodes[w].perm == Perm::Active,
{
    reveal(ti);
    if w != p {
        assert(anc_ok(of_node(a.nodes[p]), of_node(a.nodes[w])));
    }
}

} // verus!
