// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Loops with contracts in runs with pointers created from integers: the check's events against
//! the instance's, after a loop head.
//!
//! Theorem 22's one-event argument (`lemma_csim_step`) on `crel_i`: while the check accepts an
//! event, the instance accepts it too and the two states stay related. An access or a
//! deallocation through a pointer created from an integer or through a tag of a wildcard tree
//! never passes in the check after a head (it chose `unknown_exposed`), so the accesses that pass
//! are through tags of the allocation's own tree, which reach the same slots in both runs.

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
use crate::watched_kinst::*;
use crate::watched_kloopr::*;
use crate::watched_kcontract::*;
use crate::watched_kbook::*;
use crate::watched_kint::*;
use crate::watched_kcompose::{lemma_kend_parts, lemma_m6_bit6, kpick, lemma_kapply_shape, lemma_kend_rest};

verus! {

// =============================================================================================
// The instance's facts, and what `crel_i` says
// =============================================================================================

/// The facts the instance gives at an event: theorem 14's structure and the slots' shapes.
pub open spec fn cctx_i(a: AbsState, dc: XDrv) -> bool {
    &&& xrel(a, dc)
    &&& kall_raw2(dc.s)
}

/// What `cctx_i` says of the sizes and the slots.
pub proof fn lemma_cctx_i_get(a: AbsState, dc: XDrv)
    requires
        cctx_i(a, dc),
    ensures
        dc.tags.len() == a.count,
        dc.hold.len() == 6,
        kall_raw2(dc.s),
        ti(a),
        xrel(a, dc),
        forall|j: int| 0 <= j < 6 && #[trigger] kslot(dc.s, j).chosen ==> dc.hold[j] < a.count,
        forall|e: nat| e < a.count ==> #[trigger] xtag_ok(a, dc, e),
        forall|j: int| 0 <= j < 6 ==> #[trigger] xslot_ok(a, dc, j),
{
    lemma_xstr_get(a, dc);
    lemma_xstr_slot(a, dc, 0);
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(dc.s, j).chosen implies dc.hold[j]
        < a.count by {
        assert(xslot_ok(a, dc, j));
    }
}

/// What `crel_i` says of tag `q` and of the slots.
pub proof fn lemma_ci_get(a: AbsState, dc: XDrv, dk: XDrv, q: nat)
    requires
        crel_i(a, dc, dk),
    ensures
        dk.tags.len() == dc.tags.len(),
        q < dk.tags.len() ==> ccode_rel(dc.s, dc.tags[q as int], dk.s, dk.tags[q as int]),
        crel_slotw(dc, dk, 0) && crel_slotw(dc, dk, 1),
        forall|j: int| 2 <= j < 6 ==> #[trigger] crel_eslotw(dc, dk, j),
        forall|j: int| 0 <= j < 6 ==> #[trigger] cdead_main(dc, dk, j),
        dk.s.lost == dc.s.lost && dk.s.tree_count == dc.s.tree_count,
        dk.s.tree_older == dc.s.tree_older,
        dk.s.expose_slots == dc.s.expose_slots,
        dk.s.exposed_values == dc.s.exposed_values,
        dk.s.cell & 3u8 == 0u8 && dc.s.cell & 3u8 == 0u8,
        dk.s.unknown_exposed,
        forall|q2: nat, j: int|
            #![trigger kslot(dc.s, j), a.nodes[q2].ancestors.contains(dc.hold[j])]
            q2 < a.count && 0 <= j < 6 && clive(dk, q2) && kslot(dc.s, j).chosen
                && a.nodes[q2].ancestors.contains(dc.hold[j]) ==> clive(dk, dc.hold[j]),
        forall|j: int|
            2 <= j < 6 && #[trigger] kslot(dk.s, j).chosen ==> dk.s.cell & kbit(j) == dc.s.cell
                & kbit(j),
        kanc_closed(dk.s),
        dk.roots == dc.roots,
        dk.s.tracked_object_id == dc.s.tracked_object_id,
        dk.s.tracked_offset == dc.s.tracked_offset,
        forall|j: int|
            0 <= j < 2 && #[trigger] kslot(dk.s, j).chosen ==> kslot(dk.s, j).anc == kslot(dc.s,
                j).anc & kmk(dk.s),
        forall|j: int| 0 <= j < 6 && #[trigger] kslot(dk.s, j).chosen ==> kown_code(dk, j),
{
    hide(crel_slotw);
    hide(crel_eslotw);
    hide(ccode_rel);
    hide(cdead_main);
}

// =============================================================================================
// Accesses
// =============================================================================================

/// `kaccess` through a code of the allocation's own tree is `kapply` then `kwrote`.
pub proof fn lemma_kaccess_main_form(s: KState, c: u8, wr: bool)
    requires
        !s.lost,
        c <= 0xCDu8,
        s.tree_count == 0 || ktree_of(s, c) == 0,
    ensures
        kaccess(s, c, wr, true).0 == kapply(s, kbelow(c), !kbelow(c) & 63u8, wr).0,
        kaccess(s, c, wr, true).1 == kwrote(kapply(s, kbelow(c), !kbelow(c) & 63u8, wr).1, kapply(
            s, kbelow(c), !kbelow(c) & 63u8, wr).0 == WATCHED_OK && wr),
{
    hide(kapply);
    hide(kwrote);
    hide(ktree_of);
}

/// The check accepts no access through a pointer it cannot follow: one created from an
/// integer, the unknown tag, or a tag of a wildcard tree after it chose `unknown_exposed`.
pub proof fn lemma_kaccess_i_known(s: KState, c: u8, wr: bool)
    requires
        s.unknown_exposed,
        kaccess(s, c, wr, true).0 == WATCHED_OK,
    ensures
        !s.lost,
        c <= 0xCDu8,
        s.tree_count == 0 || ktree_of(s, c) == 0,
{
    hide(kapply);
    hide(kwild);
    hide(kwrote);
    hide(ktree_of);
}

/// The masks of an access through a tag the check knows agree on `W` and `T`, and every one of
/// them the access is local to holds a tag the check knows.
pub proof fn lemma_ci_masks(a: AbsState, dc: XDrv, dk: XDrv, q: nat)
    requires
        cctx_i(a, dc),
        crel_i(a, dc, dk),
        q < a.count,
        clive(dk, q),
    ensures
        ({
            let lc = kbelow(dc.tags[q as int]);
            let lk = kbelow(dk.tags[q as int]);
            cmasks(dc, dk, lc, !lc & 63u8, lk, !lk & 63u8)
        }),
{
    hide(ccode_rel);
    lemma_cctx_i_get(a, dc);
    lemma_ci_get(a, dc, dk, q);
    let cc = dc.tags[q as int];
    let ck = dk.tags[q as int];
    reveal(ccode_rel);
    assert(xtag_ok(a, dc, q));
    let lc = kbelow(cc);
    let lk = kbelow(ck);
    assert forall|j: int| 0 <= j < 2 && #[trigger] kslot(dc.s, j).chosen && !clive(dk, dc.hold[j])
        implies lc & kbit(j) == 0u8 by {
        if lc & kbit(j) != 0u8 {
            assert(a.nodes[q].ancestors.contains(dc.hold[j]));
            assert(clive(dk, dc.hold[j]));
        }
    }
    assert forall|j: int| 0 <= j < 2 implies (lc & #[trigger] kbit(j) != 0u8) == (lk & kbit(j) != 0u8)
        && ((!lc & 63u8) & kbit(j) != 0u8) == ((!lk & 63u8) & kbit(j) != 0u8) by {
        let b = kbit(j);
        assert(b == 1u8 || b == 2u8) by {
            assert(kbit(0) == 1u8 && kbit(1) == 2u8);
        }
        assert(((lc & b != 0u8) == (lk & b != 0u8)) && (((!lc & 63u8) & b != 0u8) == ((!lk & 63u8)
            & b != 0u8))) by (bit_vector)
            requires
                lc & 3u8 == lk & 3u8,
                b == 1u8 || b == 2u8,
        ;
    }
}

/// The state after an event that changes only the slots' permissions and bookkeeping: what
/// `crel_i` needs of the two new states.
pub open spec fn crel_res_i(dc: XDrv, dk: XDrv, sc: KState, sk: KState) -> bool {
    &&& crel_slotw(XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }, 0)
    &&& crel_slotw(XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }, 1)
    &&& kplace(dc.s, sc) && kplace(dk.s, sk)
    &&& sc.lost == dc.s.lost && sk.lost == dk.s.lost
    &&& sc.expose_slots == dc.s.expose_slots && sk.expose_slots == dk.s.expose_slots
    &&& sc.exposed_values == dc.s.exposed_values && sk.exposed_values == dk.s.exposed_values
    &&& sc.tracked_object_id == dc.s.tracked_object_id && sk.tracked_object_id
        == dk.s.tracked_object_id
    &&& sc.tracked_offset == dc.s.tracked_offset && sk.tracked_offset == dk.s.tracked_offset
    &&& sk.unknown_exposed
    &&& forall|j: int|
        2 <= j < 6 && #[trigger] kslot(sk, j).chosen ==> ksim_w(kslot(sc, j), kslot(sk, j))
}

/// The codes keep their relation when both states keep their slots' places.
pub proof fn lemma_ccode_rel_place(sc: KState, sc2: KState, sk: KState, sk2: KState, cc: u8,
    ck: u8)
    requires
        ccode_rel(sc, cc, sk, ck),
        kplace(sc, sc2),
        kplace(sk, sk2),
    ensures
        ccode_rel(sc2, cc, sk2, ck),
{
    hide(ktree_of);
    hide(kslot_of);
    lemma_kplace_masks(sc, sc2, cc, kbelow(cc), 0u8);
    lemma_kplace_masks(sk, sk2, ck, kbelow(ck), 0u8);
    if ck != WATCHED_UNKNOWN_TAG {
        assert forall|j: int| 0 <= j < 6 && (kbelow(ck) & #[trigger] kbit(j)) != 0u8 implies kslot(
            sk2, j).chosen && kslot(sk2, j).tree == ktree_of(sc2, cc) by {
            lemma_kplace_j(sk, sk2, j);
        }
    }
}

/// The ancestors of the filled slots stay filled slots when the places are kept.
pub proof fn lemma_kanc_closed_place(s: KState, s2: KState)
    requires
        kanc_closed(s),
        kplace(s, s2),
    ensures
        kanc_closed(s2),
{
    hide(kchosen);
    lemma_kplace_masks(s, s2, 0u8, 0u8, 0u8);
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(s2, j).chosen implies kslot(s2, j).anc
        & !kchosen(s2) == 0u8 by {
        lemma_kplace_j(s, s2, j);
    }
}

/// `crel_i` after an event that changes only the slots' permissions and bookkeeping and the
/// tree's permissions.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_crel_i_state(a: AbsState, a2: AbsState, dc: XDrv, dk: XDrv, sc: KState,
    sk: KState)
    requires
        crel_i(a, dc, dk),
        canc_kept(a, a2),
        a2.count == a.count,
        crel_res_i(dc, dk, sc, sk),
    ensures
        crel_i(a2, XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }),
{
    hide(crel_slotw);
    hide(ccode_rel);
    hide(kplace);
    let dc2 = XDrv { s: sc, ..dc };
    let dk2 = XDrv { s: sk, ..dk };
    assert forall|q: nat, j: int|
        #![trigger kslot(dc2.s, j), a2.nodes[q].ancestors.contains(dc2.hold[j])]
        q < a2.count && 0 <= j < 6 && clive(dk2, q) && kslot(dc2.s, j).chosen
            && a2.nodes[q].ancestors.contains(dc2.hold[j]) implies clive(dk2, dc2.hold[j]) by {
        assert(a2.nodes[q].ancestors == a.nodes[q].ancestors);
        assert(a.nodes[q].ancestors.contains(dc.hold[j]));
        reveal(kplace);
        lemma_kplace_j(dc.s, sc, j);
        assert(kslot(dc.s, j).chosen);
    }
    assert forall|q: int| 0 <= q < dk2.tags.len() implies #[trigger] ccode_rel(dc2.s, dc2.tags[q],
        dk2.s, dk2.tags[q]) by {
        assert(ccode_rel(dc.s, dc.tags[q], dk.s, dk.tags[q]));
        lemma_ccode_rel_place(dc.s, sc, dk.s, sk, dc.tags[q], dk.tags[q]);
    }
    reveal(kplace);
    assert forall|j: int| 2 <= j < 6 implies #[trigger] crel_eslotw(dc2, dk2, j) by {
        assert(crel_eslotw(dc, dk, j));
        lemma_kplace_j(dc.s, sc, j);
        lemma_kplace_j(dk.s, sk, j);
    }
    assert forall|i: int| 2 <= i < 6 implies #[trigger] kslot(sk, i).chosen == kslot(dk.s,
        i).chosen by {
        lemma_kplace_j(dk.s, sk, i);
    }
    lemma_kmk_same(dk.s, sk);
    assert forall|j: int| 0 <= j < 2 && #[trigger] kslot(dk2.s, j).chosen implies kslot(dk2.s,
        j).anc == kslot(dc2.s, j).anc & kmk(dk2.s) by {
        lemma_kplace_j(dc.s, sc, j);
        lemma_kplace_j(dk.s, sk, j);
    }
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(dk2.s, j).chosen implies kown_code(dk2,
        j) by {
        lemma_kplace_j(dk.s, sk, j);
        assert(kown_code(dk, j));
    }
    assert forall|j: int| 0 <= j < 6 implies #[trigger] cdead_main(dc2, dk2, j) by {
        assert(cdead_main(dc, dk, j));
        lemma_kplace_j(dc.s, sc, j);
    }
    assert forall|j: int|
        2 <= j < 6 && #[trigger] kslot(dk2.s, j).chosen implies dk2.s.cell & kbit(j) == dc2.s.cell
        & kbit(j) by {
        lemma_kplace_j(dk.s, sk, j);
    }
    lemma_kanc_closed_place(dk.s, sk);
}

/// `kaccess` keeps the places, `lost`, and the tracked byte.
pub proof fn lemma_kaccess_i_keep(s: KState, c: u8, wr: bool)
    ensures
        kplace(s, kaccess(s, c, wr, true).1),
        kaccess(s, c, wr, true).1.lost == s.lost,
        kaccess(s, c, wr, true).1.tracked_object_id == s.tracked_object_id,
        kaccess(s, c, wr, true).1.tracked_offset == s.tracked_offset,
        kaccess(s, c, wr, true).1.expose_slots == s.expose_slots,
        kaccess(s, c, wr, true).1.exposed_values == s.exposed_values,
        kaccess(s, c, wr, true).1.unknown_exposed == s.unknown_exposed,
{
    hide(kapply);
    hide(kwild);
    hide(kwrote);
    hide(ktree_of);
    lemma_kaccess_kshape(s, c, wr, true);
    lemma_kshape_kplace(s, kaccess(s, c, wr, true).1);
    lemma_kaccess_flags_i(s, c, wr);
}

/// `kaccess` changes neither `lost` nor the tracked byte.
pub proof fn lemma_kaccess_flags_i(s: KState, c: u8, wr: bool)
    ensures
        kaccess(s, c, wr, true).1.lost == s.lost,
        kaccess(s, c, wr, true).1.tracked_object_id == s.tracked_object_id,
        kaccess(s, c, wr, true).1.tracked_offset == s.tracked_offset,
{
    hide(step_fn);
    hide(check_fn);
    hide(kwrote_slot);
    hide(kkeep_slot);
    hide(ktree_of);
    hide(kwild_pre);
    hide(kwild_local);
    hide(kwild_foreign);
}

/// The main access of the two runs, through the codes `cc` and `ck` of the allocation's own
/// tree: the same verdict, and `W` and `T` stay related.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ci_access_main(dc: XDrv, dk: XDrv, cc: u8, ck: u8, wr: bool)
    requires
        crel_slotw(dc, dk, 0),
        crel_slotw(dc, dk, 1),
        kraw2(dc.s.w) && kraw2(dc.s.t),
        !dc.s.lost && !dk.s.lost,
        cc <= 0xCDu8 && ck <= 0xCDu8,
        dc.s.tree_count == 0 || ktree_of(dc.s, cc) == 0,
        dk.s.tree_count == 0 || ktree_of(dk.s, ck) == 0,
        cmasks(dc, dk, kbelow(cc), !kbelow(cc) & 63u8, kbelow(ck), !kbelow(ck) & 63u8),
        kaccess(dk.s, ck, wr, true).0 == WATCHED_OK,
        dc.s.cell & 3u8 == 0u8 && dk.s.cell & 3u8 == 0u8,
    ensures
        kaccess(dc.s, cc, wr, true).0 == WATCHED_OK,
        crel_slotw(XDrv { s: kaccess(dc.s, cc, wr, true).1, ..dc }, XDrv { s: kaccess(dk.s, ck, wr,
            true).1, ..dk }, 0),
        crel_slotw(XDrv { s: kaccess(dc.s, cc, wr, true).1, ..dc }, XDrv { s: kaccess(dk.s, ck, wr,
            true).1, ..dk }, 1),
{
    hide(kaccess);
    hide(kapply);
    hide(kwrote);
    hide(crel_slotw);
    hide(cmasks);
    hide(ktree_of);
    lemma_kaccess_main_form(dc.s, cc, wr);
    lemma_kaccess_main_form(dk.s, ck, wr);
    let lc = kbelow(cc);
    let lk = kbelow(ck);
    lemma_cell3(dc.s.cell);
    lemma_cell3(dk.s.cell);
    reveal(crel_slotw);
    lemma_capply_code_w(dc, dk, lc, !lc & 63u8, lk, !lk & 63u8, wr);
    lemma_crel_kaccess_slot_w(dc, dk, lc, !lc & 63u8, lk, !lk & 63u8, wr, 0);
    lemma_crel_kaccess_slot_w(dc, dk, lc, !lc & 63u8, lk, !lk & 63u8, wr, 1);
}

/// An exposure slot the check holds through the main access of the two runs: the same step.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ci_access_e(dc: XDrv, dk: XDrv, cc: u8, ck: u8, wr: bool, j: int)
    requires
        2 <= j < 6,
        kslot(dk.s, j).chosen,
        kslot(dc.s, j).chosen,
        ksim_w(kslot(dc.s, j), kslot(dk.s, j)),
        kbelow(ck) == kbelow(cc) & kmk(dk.s),
        dk.s.cell & kbit(j) == dc.s.cell & kbit(j),
        !dc.s.lost && !dk.s.lost,
        cc <= 0xCDu8 && ck <= 0xCDu8,
        dc.s.tree_count == 0 || ktree_of(dc.s, cc) == 0,
        dk.s.tree_count == 0 || ktree_of(dk.s, ck) == 0,
        kaccess(dk.s, ck, wr, true).0 == WATCHED_OK,
        kaccess(dc.s, cc, wr, true).0 == WATCHED_OK,
    ensures
        ksim_w(kslot(kaccess(dc.s, cc, wr, true).1, j), kslot(kaccess(dk.s, ck, wr, true).1, j)),
{
    hide(kaccess);
    hide(kapply);
    hide(kwrote);
    hide(ksim_w);
    hide(ktree_of);
    hide(step_fn);
    hide(kmk);
    lemma_kaccess_main_form(dc.s, cc, wr);
    lemma_kaccess_main_form(dk.s, ck, wr);
    let lc = kbelow(cc);
    let lk = kbelow(ck);
    let fc = !lc & 63u8;
    let fk = !lk & 63u8;
    lemma_kapply_j(dc.s, lc, fc, wr, j);
    lemma_kapply_j(dk.s, lk, fk, wr, j);
    lemma_kmk_bit(dk.s, j);
    let b = kbit(j);
    let mk = kmk(dk.s);
    assert(b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8) by {
        assert(kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8 && kbit(5) == 32u8);
    }
    assert((lc & b != 0u8) == (lk & b != 0u8) && (fc & b != 0u8) == (fk & b != 0u8)) by (
    bit_vector)
        requires
            lk == lc & mk,
            mk & b != 0u8,
            fc == !lc & 63u8,
            fk == !lk & 63u8,
            b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
    ;
    let rc = kapply(dc.s, lc, fc, wr);
    let rk = kapply(dk.s, lk, fk, wr);
    let x = kslot(dc.s, j);
    let y = kslot(dk.s, j);
    let nc = dc.s.cell & b == 0u8;
    assert(rc.0 == WATCHED_OK && rk.0 == WATCHED_OK);
    lemma_ksimw_step(x, y, x.chosen && lc & b != 0u8 && nc && true, x.chosen && fc & b != 0u8 && nc
        && true, wr);
    assert(y.chosen == x.chosen) by {
        reveal(ksim_w);
    }
    lemma_kwrote_j(rc.1, wr, j);
    lemma_kwrote_j(rk.1, wr, j);
    lemma_ksimw_wrote(kslot(rc.1, j), kslot(rk.1, j), wr, wr);
}

/// The rest of `crel_res_i` after an access.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ci_access_rest(dc: XDrv, dk: XDrv, cc: u8, ck: u8, wr: bool)
    requires
        crel_slotw(XDrv { s: kaccess(dc.s, cc, wr, true).1, ..dc }, XDrv { s: kaccess(dk.s, ck, wr,
            true).1, ..dk }, 0),
        crel_slotw(XDrv { s: kaccess(dc.s, cc, wr, true).1, ..dc }, XDrv { s: kaccess(dk.s, ck, wr,
            true).1, ..dk }, 1),
        dk.s.unknown_exposed,
        forall|j: int|
            2 <= j < 6 && #[trigger] kslot(dk.s, j).chosen ==> ksim_w(kslot(kaccess(dc.s, cc, wr,
                true).1, j), kslot(kaccess(dk.s, ck, wr, true).1, j)),
    ensures
        crel_res_i(dc, dk, kaccess(dc.s, cc, wr, true).1, kaccess(dk.s, ck, wr, true).1),
{
    hide(kaccess);
    hide(crel_slotw);
    hide(kplace);
    hide(ksim_w);
    lemma_kaccess_i_keep(dc.s, cc, wr);
    lemma_kaccess_i_keep(dk.s, ck, wr);
    let sk = kaccess(dk.s, ck, wr, true).1;
    assert forall|j: int| 2 <= j < 6 && #[trigger] kslot(sk, j).chosen implies ksim_w(kslot(
        kaccess(dc.s, cc, wr, true).1, j), kslot(sk, j)) by {
        reveal(kplace);
        lemma_kplace_j(dk.s, sk, j);
    }
}

/// An access in the two runs, where the check's pointer has code `ck`: the check's `OK` gives
/// the instance's, and the states stay related.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ci_access(a: AbsState, dc: XDrv, dk: XDrv, p: TPtr, wr: bool, ck: u8)
    requires
        cctx_i(a, dc),
        crel_i(a, dc, dk),
        ck == xtag(dk, p) || ck == WATCHED_UNKNOWN_TAG,
        kaccess(dk.s, ck, wr, true).0 == WATCHED_OK,
    ensures
        kaccess(dc.s, xtag(dc, p), wr, true).0 == WATCHED_OK,
        ck == xtag(dk, p),
        ck <= 0xCDu8 && xtag(dc, p) <= 0xCDu8,
        p is Tag && p->Tag_0 < a.count && clive(dk, p->Tag_0),
        crel_res_i(dc, dk, kaccess(dc.s, xtag(dc, p), wr, true).1, kaccess(dk.s, ck, wr, true).1),
{
    hide(kaccess);
    hide(cctx_i);
    hide(crel_i);
    hide(crel_slotw);
    hide(cmasks);
    hide(ktree_of);
    hide(crel_res_i);
    hide(ccode_rel);
    lemma_ci_get(a, dc, dk, 0);
    lemma_cctx_i_get(a, dc);
    lemma_kaccess_i_known(dk.s, ck, wr);
    assert(ck != WATCHED_UNKNOWN_TAG);
    assert(!(p is Int)) by {
        if p is Int {
            assert(xtag(dk, p) == WATCHED_EXPOSED_TAG);
        }
    }
    assert(!(p is Unknown));
    let q = p->Tag_0;
    assert(q < dk.tags.len());
    lemma_ci_get(a, dc, dk, q);
    assert(clive(dk, q));
    let cc = dc.tags[q as int];
    assert(ck == dk.tags[q as int]);
    reveal(ccode_rel);
    assert(cc <= 0xCDu8 && ktree_of(dk.s, ck) == ktree_of(dc.s, cc));
    lemma_ci_masks(a, dc, dk, q);
    lemma_ci_access_main(dc, dk, cc, ck, wr);
    assert forall|j: int| 2 <= j < 6 && #[trigger] kslot(dk.s, j).chosen implies ksim_w(kslot(
        kaccess(dc.s, cc, wr, true).1, j), kslot(kaccess(dk.s, ck, wr, true).1, j)) by {
        assert(crel_eslotw(dc, dk, j));
        assert(kbelow(ck) == kbelow(cc) & kmk(dk.s));
        lemma_ci_access_e(dc, dk, cc, ck, wr, j);
    }
    lemma_ci_access_rest(dc, dk, cc, ck, wr);
}

// =============================================================================================
// Deallocations and exposures
// =============================================================================================

/// A deallocation in the two runs.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ci_dealloc(a: AbsState, dc: XDrv, dk: XDrv, p: TPtr, ck: u8)
    requires
        cctx_i(a, dc),
        crel_i(a, dc, dk),
        ck == xtag(dk, p) || ck == WATCHED_UNKNOWN_TAG,
        kdealloc(dk.s, ck, true).0 == WATCHED_OK,
    ensures
        kdealloc(dc.s, xtag(dc, p), true).0 == WATCHED_OK,
        crel_res_i(dc, dk, kdealloc(dc.s, xtag(dc, p), true).1, kdealloc(dk.s, ck, true).1),
{
    hide(kaccess);
    hide(cctx_i);
    hide(crel_i);
    hide(crel_slotw);
    hide(crel_res_i);
    hide(ksim_w);
    hide(kplace);
    let rk = kaccess(dk.s, ck, true, true);
    assert(rk.0 == WATCHED_OK);
    lemma_ci_access(a, dc, dk, p, true, ck);
    let c = xtag(dc, p);
    let rc = kaccess(dc.s, c, true, true);
    reveal(crel_res_i);
    reveal(crel_slotw);
    let x = rc.1.w;
    let y = rk.1.w;
    assert(crel_vw(kslot(rc.1, 0), kslot(rk.1, 0), clive(dk, dc.hold[0]), dc.hold[0],
        dk.hold[0]));
    assert(!(y.protected && y.strong && y.initialized));
    if x.chosen {
        if clive(dk, dc.hold[0]) {
            reveal(ksim_w);
        }
    } else {
        lemma_cctx_i_get(a, dc);
        lemma_kaccess_i_keep(dc.s, c, true);
        reveal(kplace);
        assert(!kslot(dc.s, 0).chosen);
        assert(kraw2(dc.s.w));
        lemma_ci_get(a, dc, dk, 0);
        lemma_kaccess_i_known(dk.s, ck, true);
        reveal(ccode_rel);
        lemma_ci_get(a, dc, dk, p->Tag_0);
        lemma_kaccess_main_form(dc.s, c, true);
        lemma_kaccess_w_free_i(dc.s, c);
    }
    assert(!(x.protected && x.strong && x.initialized));
}

/// A free `W` stays unprotected through an access of the allocation's own tree.
pub proof fn lemma_kaccess_w_free_i(s: KState, c: u8)
    requires
        !s.lost,
        c <= 0xCDu8,
        s.tree_count == 0 || ktree_of(s, c) == 0,
        !s.w.chosen,
        kraw2(s.w),
    ensures
        !kaccess(s, c, true, true).1.w.protected,
{
    hide(kaccess);
    hide(kapply);
    hide(kwrote);
    hide(step_fn);
    hide(ktree_of);
    lemma_kaccess_main_form(s, c, true);
    let l = kbelow(c);
    let f = !kbelow(c) & 63u8;
    let r = kapply(s, l, f, true);
    lemma_kapply_j(s, l, f, true, 0);
    lemma_slot_none(s.w, true);
    lemma_kwrote_j(r.1, r.0 == WATCHED_OK, 0);
}

/// An exposure never clears `unknown_exposed`.
pub proof fn lemma_kexpose_unknown(s: KState, tag: u8)
    ensures
        s.unknown_exposed ==> kexpose(s, tag, true).1.unknown_exposed,
{
    hide(kslot_of);
    hide(kcell_mark_first);
}

/// Two states equal but for the exposure bookkeeping keep the slots' places.
pub proof fn lemma_kbx_kplace(s1: KState, s2: KState)
    requires
        kbx(s1, s2),
    ensures
        kplace(s2, s1),
{
}

/// The check's state after an exposure, as `xnext_w` makes it: `kexpose`'s, or the state with
/// `many_exposed` set.
pub open spec fn cexp_state(d: XDrv, ck: u8, feasible: bool) -> KState {
    if feasible {
        kexpose(d.s, ck, true).1
    } else {
        KState { many_exposed: true, ..d.s }
    }
}

/// An exposure in the two runs: the states stay related.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ci_expose(a: AbsState, dc: XDrv, dk: XDrv, c: u8, ck: u8, feasible: bool)
    requires
        crel_i(a, dc, dk),
    ensures
        crel_res_i(dc, dk, kexpose(dc.s, c, true).1, cexp_state(dk, ck, feasible)),
{
    hide(kexpose);
    hide(crel_i);
    hide(crel_vw);
    hide(crel_slotw);
    hide(kslot_of);
    hide(m6);
    hide(kbx);
    hide(kplace);
    lemma_ci_get(a, dc, dk, 0);
    let sc = kexpose(dc.s, c, true).1;
    let sk = cexp_state(dk, ck, feasible);
    lemma_kexpose_bx(dc.s, c, true);
    lemma_kexpose_bx(dk.s, ck, true);
    lemma_kexpose_unknown(dk.s, ck);
    lemma_kbx_refl(dk.s);
    assert(kbx(sk, dk.s)) by {
        if !feasible {
            reveal(kbx);
        }
    }
    assert(sk.unknown_exposed);
    lemma_kbx_kplace(sc, dc.s);
    lemma_kbx_kplace(sk, dk.s);
    reveal(kbx);
    assert(sbx(sc.w, dc.s.w) && sbx(sc.t, dc.s.t) && sbx(sk.w, dk.s.w) && sbx(sk.t, dk.s.t));
    reveal(crel_slotw);
    reveal(crel_vw);
    assert(kslot(sc, 0) == sc.w && kslot(sc, 1) == sc.t && kslot(dc.s, 0) == dc.s.w && kslot(dc.s,
        1) == dc.s.t);
    assert(kslot(sk, 0) == sk.w && kslot(sk, 1) == sk.t && kslot(dk.s, 0) == dk.s.w && kslot(dk.s,
        1) == dk.s.t);
    lemma_ci_expose_e(a, dc, dk, sc, sk);
}

/// The exposure slots the check holds through an exposure: only exposure marks change.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ci_expose_e(a: AbsState, dc: XDrv, dk: XDrv, sc: KState, sk: KState)
    requires
        crel_i(a, dc, dk),
        kbx(sc, dc.s),
        kbx(sk, dk.s),
    ensures
        forall|j: int|
            2 <= j < 6 && #[trigger] kslot(sk, j).chosen ==> ksim_w(kslot(sc, j), kslot(sk, j)),
{
    hide(crel_i);
    hide(ksim_w);
    lemma_ci_get(a, dc, dk, 0);
    assert forall|j: int| 2 <= j < 6 && #[trigger] kslot(sk, j).chosen implies ksim_w(kslot(sc,
        j), kslot(sk, j)) by {
        assert(crel_eslotw(dc, dk, j));
        assert(sbx(kslot(sc, j), kslot(dc.s, j)) && sbx(kslot(sk, j), kslot(dk.s, j)));
        reveal(ksim_w);
    }
}

// =============================================================================================
// Protector ends
// =============================================================================================

/// The state the check's protector end runs on after a loop head.
pub open spec fn kmany(s: KState) -> KState {
    KState { many_exposed: true, ..s }
}

/// `kend_skip` on `kmany(s)` is `kend_skip` on `s` with `many_exposed` set.
#[verifier::spinoff_prover]
pub proof fn lemma_kend_skip_many(s: KState, c: u8)
    ensures
        kend_plan(kmany(s), c) == kend_plan(s, c),
        kend_skip(kmany(s), c) == kmany(kend_skip(s, c)),
{
    hide(kskip_slot);
    hide(kslot_of);
    hide(kwild_slots);
    assert(kslot_of(kmany(s), kbelow(c)) == kslot_of(s, kbelow(c))) by {
        reveal(kslot_of);
    }
    assert(kwild_slots(kmany(s)) == kwild_slots(s)) by {
        reveal(kwild_slots);
    }
}

/// The access of `kend` on `kmany(s)` is that on `s` but for `many` (which then holds whenever a
/// slot of a wildcard tree is filled and the access applies).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_kend_acc_many(s: KState, s1: KState, c: u8)
    ensures
        ({
            let am = kend_acc(kmany(s), kmany(s1), c);
            let a = kend_acc(s, s1, c);
            &&& am.applies == a.applies && am.is_write == a.is_write && am.anc == a.anc
            &&& am.in_wild_tree == a.in_wild_tree && am.descendants == a.descendants
            &&& am.skip == a.skip
            &&& am.many == (a.applies && !a.in_wild_tree && kend_plan(s, c).wild_slots != 0)
            &&& !am.many ==> am.go == a.go && am.local == a.local && am.foreign == a.foreign
                && !a.many
        }),
{
    hide(kslot_of);
    hide(kwild_slots);
    hide(kholders);
    hide(kexposed);
    hide(kskipped);
    hide(kchosen);
    lemma_kend_skip_many(s, c);
    assert(kholders(kmany(s1), kend_plan(s, c).ends & 3u8) == kholders(s1, kend_plan(s, c).ends
        & 3u8)) by {
        reveal(kholders);
    }
    assert(kexposed(kmany(s1)) == kexposed(s1)) by {
        reveal(kexposed);
    }
    assert(kchosen(kmany(s1)) == kchosen(s1)) by {
        reveal(kchosen);
    }
    assert forall|mine: u8| kskipped(kmany(s1), mine) == kskipped(s1, mine) by {
        reveal(kskipped);
    }
}

/// `kapply` on `kmany(s)` is `kapply` on `s` with `many_exposed` set.
pub proof fn lemma_kapply_many(s: KState, l: u8, f: u8, wr: bool)
    ensures
        kapply(kmany(s), l, f, wr).0 == kapply(s, l, f, wr).0,
        kapply(kmany(s), l, f, wr).1 == kmany(kapply(s, l, f, wr).1),
{
    hide(step_fn);
    hide(check_fn);
}

/// `kunprotect` on `kmany(s)` is `kunprotect` on `s` with `many_exposed` set.
pub proof fn lemma_kunprotect_many(s: KState, e: u8)
    ensures
        kunprotect(kmany(s), e) == kmany(kunprotect(s, e)),
{
    hide(unprotect_fn);
}

/// A protector end that passes: no orphan, no wildcard tree, no `many`, and its access passes.
pub proof fn lemma_kend_ok_parts(s: KState, c: u8)
    requires
        !s.lost,
        kend(s, c).0 == WATCHED_OK,
    ensures
        ({
            let p = kend_plan(s, c);
            let s1 = kend_skip(s, c);
            let a = kend_acc(s, s1, c);
            let r = kapply(s1, a.local, a.foreign, a.go && a.is_write);
            &&& !a.in_wild_tree && !a.many && !(p.below != 0 && p.kind == 1 && p.ends == 0)
            &&& r.0 == WATCHED_OK
            &&& kend(s, c).1 == kunprotect(r.1, p.ends)
        }),
{
    hide(kend_plan);
    hide(kend_skip);
    hide(kend_acc);
    hide(kapply);
    hide(kunprotect);
}

/// The check's protector end after a loop head (run as with `many_exposed`): when it passes,
/// it is the plain protector end with `many_exposed` set, and an end that applies its access sees
/// no slot of a wildcard tree.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_kend_many_restore(s: KState, c: u8)
    requires
        kend(kmany(s), c).0 == WATCHED_OK,
    ensures
        !s.lost,
        kend(s, c).0 == WATCHED_OK,
        kend(kmany(s), c).1 == kmany(kend(s, c).1),
        kend_acc(s, kend_skip(s, c), c).applies ==> kend_plan(s, c).wild_slots == 0,
{
    hide(kend);
    hide(kend_plan);
    hide(kend_skip);
    hide(kend_acc);
    hide(kapply);
    hide(kunprotect);
    hide(kmany);
    let m = kmany(s);
    assert(!s.lost && !m.lost) by {
        reveal(kmany);
        reveal(kend);
    }
    lemma_kend_ok_parts(m, c);
    lemma_kend_skip_many(s, c);
    let s1 = kend_skip(s, c);
    lemma_kend_acc_many(s, s1, c);
    let a = kend_acc(s, s1, c);
    let p = kend_plan(s, c);
    lemma_kapply_many(s1, a.local, a.foreign, a.go && a.is_write);
    let r = kapply(s1, a.local, a.foreign, a.go && a.is_write);
    lemma_kunprotect_many(r.1, p.ends);
    lemma_kend_parts(s, c);
}

/// Restoring `many_exposed` after `kmany`.
pub proof fn lemma_krestore(x: KState)
    ensures
        (KState { many_exposed: x.many_exposed, ..kmany(x) }) == x,
{
}

/// `kend` keeps `many_exposed`.
pub proof fn lemma_kend_many_same(s: KState, c: u8)
    requires
        !s.lost,
    ensures
        kend(s, c).1.many_exposed == s.many_exposed,
{
    hide(kend_plan);
    hide(kend_acc);
    hide(kskip_slot);
    hide(step_fn);
    hide(check_fn);
    hide(unprotect_fn);
}

/// A bit of `a & !b` for a one-bit mask.
pub proof fn lemma_andnot_bit(a: u8, b: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        ((a & !b) & kbit(j) != 0u8) == ((a & kbit(j) != 0u8) && !(b & kbit(j) != 0u8)),
{
    let k = kbit(j);
    assert(k == 1u8 || k == 2u8 || k == 4u8 || k == 8u8 || k == 16u8 || k == 32u8);
    assert(((a & !b) & k != 0u8) == ((a & k != 0u8) && !(b & k != 0u8))) by (bit_vector)
        requires
            k == 1u8 || k == 2u8 || k == 4u8 || k == 8u8 || k == 16u8 || k == 32u8,
    ;
}

/// Bit `j` of the slots of wildcard trees.
pub proof fn lemma_kwild_j(s: KState, j: int)
    requires
        0 <= j < 6,
    ensures
        (kwild_slots(s) & kbit(j) != 0u8) == (s.tree_count != 0 && kslot(s, j).chosen && kslot(s,
            j).tree != 0),
        kwild_slots(s) < 64,
{
    hide(kchosen);
    hide(ktree_slots);
    if s.tree_count != 0 {
        lemma_kmasks_j(s, j);
        lemma_andnot_bit(kchosen(s), ktree_slots(s, 0), j);
        reveal(ktree_slots);
        lemma_m6_kbit(s.w.chosen && s.w.tree == 0, s.t.chosen && s.t.tree == 0, s.e1.chosen
            && s.e1.tree == 0, s.e2.chosen && s.e2.tree == 0, s.e3.chosen && s.e3.tree == 0,
            s.e4.chosen && s.e4.tree == 0, j);
        reveal(kchosen);
        let c = kchosen(s);
        let t = ktree_slots(s, 0);
        lemma_m6_bit6(s.w.chosen, s.t.chosen, s.e1.chosen, s.e2.chosen, s.e3.chosen, s.e4.chosen);
        assert(c < 64);
        assert((c & !t) < 64) by (bit_vector)
            requires
                c < 64,
        ;
    } else {
        lemma_kbit_nonzero(0u8, j);
    }
}

/// The two runs fill the slots of wildcard trees alike.
pub proof fn lemma_ci_wild(a: AbsState, dc: XDrv, dk: XDrv)
    requires
        crel_i(a, dc, dk),
    ensures
        kwild_slots(dk.s) == kwild_slots(dc.s),
{
    hide(kwild_slots);
    hide(crel_slotw);
    hide(crel_eslotw);
    hide(cdead_main);
    assert forall|j: int| 0 <= j < 6 implies (kwild_slots(dk.s) & #[trigger] kbit(j) != 0u8) == (
        kwild_slots(dc.s) & kbit(j) != 0u8) by {
        lemma_kwild_j(dk.s, j);
        lemma_kwild_j(dc.s, j);
        assert(cdead_main(dc, dk, j));
        reveal(cdead_main);
        if j < 2 {
            assert(crel_slotw(dc, dk, j));
            reveal(crel_slotw);
        } else {
            assert(crel_eslotw(dc, dk, j));
            reveal(crel_eslotw);
        }
    }
    lemma_kwild_j(dk.s, 0);
    lemma_kwild_j(dc.s, 0);
    lemma_mask_eq(kwild_slots(dk.s), kwild_slots(dc.s));
}

/// Whether the end of slot `i`'s own reference applies its access.
pub open spec fn kapplies(s: KState, i: int) -> bool {
    kslot(s, i).protected && kslot(s, i).initialized && kslot(s, i).valid
}

/// The skipped-end bookkeeping changes only `maybe_disabled` of `W` and `T`.
pub proof fn lemma_kend_skip_wt(s: KState, c: u8, j: int)
    requires
        0 <= j < 2,
    ensures
        kslot(kend_skip(s, c), j) == (WatchedSlot {
            maybe_disabled: kslot(kend_skip(s, c), j).maybe_disabled,
            ..kslot(s, j)
        }),
{
    hide(kend_plan);
    lemma_kend_skip_j(s, c, j);
}

/// The end of `W`'s or `T`'s own reference (slot `i`), when no slot of a wildcard tree is filled
/// or the end does not apply its access: the skipped-end bookkeeping, the access (with the masks
/// of the state after the bookkeeping), and the unprotect.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_kend_own_form_i(s: KState, c: u8, i: int)
    requires
        !s.lost,
        0 <= i < 2,
        kend_plan(s, c).ends & 3u8 == kbit(i),
        kapplies(s, i) ==> kwild_slots(s) == 0,
    ensures
        ({
            let s1 = kend_skip(s, c);
            let m = cend_masks(s1, i);
            let r = kapply(s1, m.0, m.1, m.2);
            &&& kend(s, c).0 == r.0
            &&& kend(s, c).1 == kunprotect(r.1, kend_plan(s, c).ends)
            &&& kapplies(s1, i) == kapplies(s, i)
        }),
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(kskip_slot);
    hide(kholders);
    hide(kexposed);
    hide(kskipped);
    hide(kchosen);
    hide(kwild_slots);
    hide(kend_skip);
    let p = kend_plan(s, c);
    let s1 = kend_skip(s, c);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8);
    let e = p.ends;
    assert((e & 1u8 != 0u8) == (i == 0) && (e & 2u8 != 0u8) == (i == 1)) by {
        assert(e & 3u8 == 1u8 ==> e & 1u8 != 0u8 && e & 2u8 == 0u8) by (bit_vector);
        assert(e & 3u8 == 2u8 ==> e & 1u8 == 0u8 && e & 2u8 != 0u8) by (bit_vector);
    }
    assert(p.is_w == (i == 0) && p.is_t == (i == 1));
    assert(e != 0u8) by {
        assert(e & 3u8 != 0u8 ==> e != 0u8) by (bit_vector);
    }
    assert(p.below != 0 && p.kind == 1) by {
        assert(0u8 & 3u8 == 0u8) by (bit_vector);
    }
    lemma_kend_parts(s, c);
    lemma_kend_skip_wt(s, c, 0);
    lemma_kend_skip_wt(s, c, 1);
    lemma_kend_skip_keep(s, c, 0);
    let a = kend_acc(s, s1, c);
    let x = kslot(s1, i);
    assert(kslot(s1, 0) == s1.w && kslot(s1, 1) == s1.t);
    assert(a.applies == (x.protected && x.initialized && x.valid));
    assert(a.is_write == (x.active && !x.frozen));
    assert(a.anc == x.anc);
    assert(e & 3u8 == kbit(i));
    assert(!(p.below != 0 && p.kind == 1 && p.ends == 0));
    if a.applies {
        assert(kapplies(s, i));
        assert(p.wild_slots == 0u8);
        assert(1u8 & 0u8 == 0u8 && 2u8 & 0u8 == 0u8) by (bit_vector);
        assert(!a.in_wild_tree && !a.many);
        assert(a.skip == 0u8);
        let desc = kholders(s1, kbit(i)) & !kbit(i);
        let f0 = kchosen(s1) & !x.anc & !desc;
        assert(f0 & !0u8 == f0) by (bit_vector);
        assert(a.descendants == desc);
        assert(a.foreign == f0);
    } else {
        assert(!a.in_wild_tree && !a.many && !a.go);
    }
}

/// The end of an own reference of slot `i`, on slot `j`: the access, then the unprotect.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kend_own_j_i(s: KState, c: u8, i: int, j: int)
    requires
        !s.lost,
        0 <= i < 2,
        0 <= j < 6,
        kend_plan(s, c).ends & 3u8 == kbit(i),
        kapplies(s, i) ==> kwild_slots(s) == 0,
    ensures
        ({
            let s1 = kend_skip(s, c);
            let m = cend_masks(s1, i);
            &&& kslot(kend(s, c).1, j) == unprotect_fn(kslot(kapply(s1, m.0, m.1, m.2).1, j),
                kend_plan(s, c).ends & kbit(j) != 0u8)
            &&& kend(s, c).0 == kapply(s1, m.0, m.1, m.2).0
        }),
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(unprotect_fn);
    hide(kend_skip);
    lemma_kend_own_form_i(s, c, i);
    let s1 = kend_skip(s, c);
    let m = cend_masks(s1, i);
    lemma_kunprotect_j(kapply(s1, m.0, m.1, m.2).1, kend_plan(s, c).ends, j);
}

/// The facts the end of a live own reference of slot `i` (`W` or `T`) needs.
pub open spec fn cend_pre_i(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int) -> bool {
    &&& cctx_i(a, dc)
    &&& crel_i(a, dc, dk)
    &&& 0 <= i < 2
    &&& t < a.count
    &&& clive(dk, t)
    &&& kslot(dc.s, i).chosen
    &&& dc.hold[i] == t
    &&& kslot_of(dc.s, kbelow(dc.tags[t as int])) == kbit(i)
    &&& 0x40u8 <= dc.tags[t as int] < 0x80u8
    &&& kbelow(dc.tags[t as int]) != 0u8
    &&& !dk.s.lost
    &&& kapplies(dk.s, i) ==> kwild_slots(dk.s) == 0
}

/// The plan of the end of a tag the check knows: the same of `W` and `T`'s own ends in both runs.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_kend_ends_wt(a: AbsState, dc: XDrv, dk: XDrv, t: nat)
    requires
        crel_i(a, dc, dk),
        t < dc.tags.len(),
        clive(dk, t),
    ensures
        kend_plan(dk.s, dk.tags[t as int]).ends & 3u8 == kend_plan(dc.s, dc.tags[t as int]).ends
            & 3u8,
{
    hide(crel_i);
    hide(kslot_of);
    lemma_ci_get(a, dc, dk, t);
    let cc = dc.tags[t as int];
    let ck = dk.tags[t as int];
    reveal(ccode_rel);
    let ec = kend_plan(dc.s, cc).ends;
    let ek = kend_plan(dk.s, ck).ends;
    let bc = kslot_of(dc.s, kbelow(cc));
    let bk = kslot_of(dk.s, kbelow(ck));
    assert((ec & 1u8 != 0u8) == kown_w(dc.s, cc) && (ec & 2u8 != 0u8) == kown_t(dc.s, cc)) by {
        if !(0x40u8 <= cc < 0x80u8 && kbelow(cc) != 0u8) {
            assert(cc <= 0xCDu8);
            assert((0x40u8 <= cc < 0x80u8) == (cc >> 6u8 == 1u8)) by (bit_vector)
                requires
                    cc <= 0xCDu8,
            ;
            assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8) by (bit_vector);
        } else {
            assert(cc >> 6u8 == 1u8) by (bit_vector)
                requires
                    0x40u8 <= cc < 0x80u8,
            ;
        }
    }
    assert((ek & 1u8 != 0u8) == kown_w(dk.s, ck) && (ek & 2u8 != 0u8) == kown_t(dk.s, ck)) by {
        if !(0x40u8 <= ck < 0x80u8 && kbelow(ck) != 0u8) {
            assert(ck <= 0xCDu8);
            assert((0x40u8 <= ck < 0x80u8) == (ck >> 6u8 == 1u8)) by (bit_vector)
                requires
                    ck <= 0xCDu8,
            ;
            assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8) by (bit_vector);
        } else {
            assert(ck >> 6u8 == 1u8) by (bit_vector)
                requires
                    0x40u8 <= ck < 0x80u8,
            ;
        }
    }
    assert(ek & 3u8 == ec & 3u8) by (bit_vector)
        requires
            (ec & 1u8 != 0u8) == (ek & 1u8 != 0u8),
            (ec & 2u8 != 0u8) == (ek & 2u8 != 0u8),
    ;
}

/// What `cend_pre_i` gives the end's slot lemmas.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cend_pre_i_get(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int)
    requires
        cend_pre_i(a, dc, dk, t, i),
    ensures
        crel_slotw(dc, dk, 0) && crel_slotw(dc, dk, 1),
        kraw2(kslot(dc.s, 0)) && kraw2(kslot(dc.s, 1)),
        !dc.s.lost && !dk.s.lost,
        kend_plan(dk.s, dk.tags[t as int]).ends & 3u8 == kbit(i),
        kend_plan(dc.s, dc.tags[t as int]).ends & 3u8 == kbit(i),
        clive(dk, dc.hold[i]),
        kslot(dc.s, i).chosen,
        0 <= i < 2,
        dc.s.cell & 3u8 == 0u8 && dk.s.cell & 3u8 == 0u8,
        kapplies(dk.s, i) == kapplies(dc.s, i),
        kapplies(dk.s, i) ==> kwild_slots(dk.s) == 0 && kwild_slots(dc.s) == 0,
{
    hide(crel_slotw);
    hide(crel_i);
    hide(cctx_i);
    hide(ksim_w);
    lemma_cctx_i_get(a, dc);
    lemma_ci_get(a, dc, dk, t);
    lemma_ci_wild(a, dc, dk);
    lemma_kend_ends_wt(a, dc, dk, t);
    let cc = dc.tags[t as int];
    lemma_kend_plan_own(dc.s, cc, i);
    assert(kbit(i) & 3u8 == kbit(i)) by {
        assert(kbit(0) == 1u8 && kbit(1) == 2u8);
        assert(1u8 & 3u8 == 1u8 && 2u8 & 3u8 == 2u8) by (bit_vector);
    }
    assert(crel_slotw(dc, dk, i));
    reveal(crel_slotw);
    reveal(ksim_w);
    assert(kslot(dc.s, 0) == dc.s.w && kslot(dc.s, 1) == dc.s.t);
    assert(kall_raw2(dc.s));
}

/// The skipped-end bookkeeping keeps the slots' places.
pub proof fn lemma_kend_skip_kplace(s: KState, c: u8)
    ensures
        kplace(s, kend_skip(s, c)),
{
    hide(kend_skip);
    assert forall|j2: int| 0 <= j2 < 6 implies kslot_place(kslot(s, j2), #[trigger] kslot(
        kend_skip(s, c), j2)) by {
        lemma_kend_skip_keep(s, c, j2);
    }
    lemma_kend_skip_keep(s, c, 0);
    let s1 = kend_skip(s, c);
    assert(kslot(s, 0) == s.w && kslot(s, 1) == s.t && kslot(s, 2) == s.e1 && kslot(s, 3) == s.e2
        && kslot(s, 4) == s.e3 && kslot(s, 5) == s.e4);
    assert(kslot(s1, 0) == s1.w && kslot(s1, 1) == s1.t && kslot(s1, 2) == s1.e1 && kslot(s1, 3)
        == s1.e2 && kslot(s1, 4) == s1.e3 && kslot(s1, 5) == s1.e4);
}

/// The skipped-end bookkeeping keeps `kraw2` of a slot.
pub proof fn lemma_kend_skip_raw(s: KState, c: u8, j: int)
    requires
        0 <= j < 6,
        kraw2(kslot(s, j)),
    ensures
        kraw2(kslot(kend_skip(s, c), j)),
{
    hide(kend_plan);
    hide(kend_skip);
    lemma_kend_skip_j(s, c, j);
}

/// The states after the skipped-end bookkeeping of the two runs: `W` and `T` stay related.
pub proof fn lemma_ci_skip_rel(dc: XDrv, dk: XDrv, cc: u8, ck: u8, j: int)
    requires
        0 <= j < 2,
        crel_slotw(dc, dk, j),
        kraw2(kslot(dc.s, j)),
    ensures
        crel_slotw(XDrv { s: kend_skip(dc.s, cc), ..dc }, XDrv { s: kend_skip(dk.s, ck), ..dk }, j),
        kraw2(kslot(kend_skip(dc.s, cc), j)),
        kplace(dc.s, kend_skip(dc.s, cc)) && kplace(dk.s, kend_skip(dk.s, ck)),
{
    hide(kend_skip);
    hide(crel_slotw);
    hide(kplace);
    lemma_kend_skip_wt(dc.s, cc, j);
    lemma_kend_skip_wt(dk.s, ck, j);
    lemma_kend_skip_raw(dc.s, cc, j);
    lemma_kend_skip_kplace(dc.s, cc);
    lemma_kend_skip_kplace(dk.s, ck);
    reveal(crel_slotw);
}

/// The masks of the end of a live own reference (slot `i`) agree, on the states after the
/// skipped-end bookkeeping.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cmasks_end_i(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int, cc: u8, ck: u8)
    requires
        cctx_i(a, dc),
        crel_i(a, dc, dk),
        0 <= i < 2,
        kslot(dc.s, i).chosen,
        dc.hold[i] == t,
        t < a.count,
        clive(dk, t),
    ensures
        ({
            let dc1 = XDrv { s: kend_skip(dc.s, cc), ..dc };
            let dk1 = XDrv { s: kend_skip(dk.s, ck), ..dk };
            let x = kslot(dc1.s, i);
            let y = kslot(dk1.s, i);
            let dsc = kholders(dc1.s, kbit(i)) & !kbit(i);
            let dsk = kholders(dk1.s, kbit(i)) & !kbit(i);
            let fc = kchosen(dc1.s) & !x.anc & !dsc;
            let fk = kchosen(dk1.s) & !y.anc & !dsk;
            cmasks(dc1, dk1, x.anc, fc, y.anc, fk)
        }),
{
    hide(crel_slotw);
    hide(ksim_w);
    hide(crel_i);
    hide(cctx_i);
    hide(kend_skip);
    lemma_cctx_i_get(a, dc);
    lemma_xstr_get(a, dc);
    lemma_ci_get(a, dc, dk, t);
    lemma_ci_skip_rel(dc, dk, cc, ck, 0);
    lemma_ci_skip_rel(dc, dk, cc, ck, 1);
    let dc1 = XDrv { s: kend_skip(dc.s, cc), ..dc };
    let dk1 = XDrv { s: kend_skip(dk.s, ck), ..dk };
    lemma_kend_skip_wt(dc.s, cc, i);
    lemma_kend_skip_wt(dk.s, ck, i);
    let x = kslot(dc1.s, i);
    let y = kslot(dk1.s, i);
    assert(crel_slotw(dc1, dk1, i));
    reveal(crel_slotw);
    reveal(ksim_w);
    assert(y.anc & 3u8 == x.anc & 3u8);
    let bi = kbit(i);
    let dsc = kholders(dc1.s, bi) & !bi;
    let dsk = kholders(dk1.s, bi) & !bi;
    let fc = kchosen(dc1.s) & !x.anc & !dsc;
    let fk = kchosen(dk1.s) & !y.anc & !dsk;
    assert forall|j: int|
        0 <= j < 2 && #[trigger] kslot(dc1.s, j).chosen && clive(dk1, dc1.hold[j]) implies (x.anc
        & kbit(j) != 0u8) == (y.anc & kbit(j) != 0u8) && (fc & kbit(j) != 0u8) == (fk & kbit(j)
        != 0u8) by {
        lemma_kholders_j(dc1.s, bi, j);
        lemma_kholders_j(dk1.s, bi, j);
        lemma_kmasks_j(dc1.s, j);
        lemma_kmasks_j(dk1.s, j);
        assert(crel_slotw(dc1, dk1, j));
        let b = kbit(j);
        assert(b == 1u8 || b == 2u8) by {
            assert(kbit(0) == 1u8 && kbit(1) == 2u8);
        }
        assert(bi == 1u8 || bi == 2u8) by {
            assert(kbit(0) == 1u8 && kbit(1) == 2u8);
        }
        let cc1 = kchosen(dc1.s);
        let ck1 = kchosen(dk1.s);
        let hc = kholders(dc1.s, bi);
        let hk = kholders(dk1.s, bi);
        let ax = x.anc;
        let ay = y.anc;
        let ajx = kslot(dc1.s, j).anc;
        let ajy = kslot(dk1.s, j).anc;
        assert(ajx & 3u8 == ajy & 3u8);
        assert((ajx & bi != 0u8) == (ajy & bi != 0u8)) by (bit_vector)
            requires
                ajx & 3u8 == ajy & 3u8,
                bi == 1u8 || bi == 2u8,
        ;
        assert((ax & b != 0u8) == (ay & b != 0u8)) by (bit_vector)
            requires
                ax & 3u8 == ay & 3u8,
                b == 1u8 || b == 2u8,
        ;
        assert(((cc1 & !ax & !(hc & !bi)) & b != 0u8) == (cc1 & b != 0u8 && ax & b == 0u8 && !(hc
            & b != 0u8 && bi & b == 0u8))) by (bit_vector)
            requires
                b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
        ;
        assert(((ck1 & !ay & !(hk & !bi)) & b != 0u8) == (ck1 & b != 0u8 && ay & b == 0u8 && !(hk
            & b != 0u8 && bi & b == 0u8))) by (bit_vector)
            requires
                b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
        ;
    }
    assert forall|j: int|
        0 <= j < 2 && #[trigger] kslot(dc1.s, j).chosen && !clive(dk1, dc1.hold[j]) implies x.anc
        & kbit(j) == 0u8 by {
        lemma_kend_skip_wt(dc.s, cc, j);
        assert(xanc_ok(a, dc, i, j));
        if x.anc & kbit(j) != 0u8 {
            assert(a.nodes[t].ancestors.contains(dc.hold[j]));
        }
    }
}

/// The end access masks of the two runs agree, on the states after the skipped-end
/// bookkeeping.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cend_masks_i(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int)
    requires
        cend_pre_i(a, dc, dk, t, i),
    ensures
        ({
            let dc1 = XDrv { s: kend_skip(dc.s, dc.tags[t as int]), ..dc };
            let dk1 = XDrv { s: kend_skip(dk.s, dk.tags[t as int]), ..dk };
            &&& cmasks(dc1, dk1, cend_masks(dc1.s, i).0, cend_masks(dc1.s, i).1, cend_masks(dk1.s,
                i).0, cend_masks(dk1.s, i).1)
            &&& cend_masks(dc1.s, i).2 == cend_masks(dk1.s, i).2
        }),
{
    hide(crel_slotw);
    hide(ksim_w);
    hide(cmasks);
    hide(kholders);
    hide(kchosen);
    hide(crel_i);
    hide(cctx_i);
    hide(kend_skip);
    hide(cend_pre_i);
    let cc = dc.tags[t as int];
    let ck = dk.tags[t as int];
    lemma_cend_pre_i_get(a, dc, dk, t, i);
    lemma_ci_skip_rel(dc, dk, cc, ck, i);
    let dc1 = XDrv { s: kend_skip(dc.s, cc), ..dc };
    let dk1 = XDrv { s: kend_skip(dk.s, ck), ..dk };
    let x = kslot(dc1.s, i);
    let y = kslot(dk1.s, i);
    reveal(crel_slotw);
    reveal(ksim_w);
    reveal(cend_pre_i);
    assert(clive(dk, t));
    assert(crel_slotw(dc1, dk1, i));
    let applies = x.protected && x.initialized && x.valid;
    assert((y.protected && y.initialized && y.valid) == applies);
    if applies {
        lemma_cmasks_end_i(a, dc, dk, t, i, cc, ck);
    } else {
        reveal(cmasks);
        assert forall|j: int| 0 <= j < 2 implies 0u8 & #[trigger] kbit(j) == 0u8 by {
            lemma_kbit_nonzero(0u8, j);
        }
    }
}

/// The two runs' ends of a live own reference of slot `i`: the same verdict.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_crel_kend_own_code_i(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int)
    requires
        cend_pre_i(a, dc, dk, t, i),
        kend(dk.s, dk.tags[t as int]).0 == WATCHED_OK,
    ensures
        kend(dc.s, dc.tags[t as int]).0 == WATCHED_OK,
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(crel_slotw);
    hide(cmasks);
    hide(cend_masks);
    hide(cend_pre_i);
    hide(kend_skip);
    let cc = dc.tags[t as int];
    let ck = dk.tags[t as int];
    lemma_cend_pre_i_get(a, dc, dk, t, i);
    lemma_kend_own_form_i(dc.s, cc, i);
    lemma_kend_own_form_i(dk.s, ck, i);
    lemma_cend_masks_i(a, dc, dk, t, i);
    lemma_ci_skip_rel(dc, dk, cc, ck, 0);
    let dc1 = XDrv { s: kend_skip(dc.s, cc), ..dc };
    let dk1 = XDrv { s: kend_skip(dk.s, ck), ..dk };
    lemma_kend_skip_keep(dc.s, cc, 0);
    lemma_kend_skip_keep(dk.s, ck, 0);
    lemma_cell3(dc1.s.cell);
    lemma_cell3(dk1.s.cell);
    assert(kraw2(dc1.s.w)) by {
        assert(kslot(dc1.s, 0) == dc1.s.w);
    }
    lemma_capply_code_w(dc1, dk1, cend_masks(dc1.s, i).0, cend_masks(dc1.s, i).1, cend_masks(
        dk1.s, i).0, cend_masks(dk1.s, i).1, cend_masks(dc1.s, i).2);
}

/// The two runs' ends of a live own reference of slot `i`: slot `j` (`W` or `T`) stays related.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_crel_kend_own_slot_i(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int, j: int)
    requires
        cend_pre_i(a, dc, dk, t, i),
        0 <= j < 2,
        kend(dk.s, dk.tags[t as int]).0 == WATCHED_OK,
    ensures
        crel_vw(kslot(kend(dc.s, dc.tags[t as int]).1, j), kslot(kend(dk.s, dk.tags[t as int]).1,
            j), clive(dk, dc.hold[j]), dc.hold[j], dk.hold[j]),
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(unprotect_fn);
    hide(crel_vw);
    hide(crel_slotw);
    hide(cmasks);
    hide(cend_masks);
    hide(cend_pre_i);
    hide(kslot);
    hide(kend_skip);
    let cc = dc.tags[t as int];
    let ck = dk.tags[t as int];
    lemma_cend_pre_i_get(a, dc, dk, t, i);
    lemma_crel_kend_own_code_i(a, dc, dk, t, i);
    lemma_cend_masks_i(a, dc, dk, t, i);
    lemma_ci_skip_rel(dc, dk, cc, ck, j);
    let dc1 = XDrv { s: kend_skip(dc.s, cc), ..dc };
    let dk1 = XDrv { s: kend_skip(dk.s, ck), ..dk };
    let mc = cend_masks(dc1.s, i);
    let mk = cend_masks(dk1.s, i);
    lemma_kend_own_j_i(dc.s, cc, i, j);
    lemma_kend_own_j_i(dk.s, ck, i, j);
    lemma_kend_own_form_i(dc.s, cc, i);
    lemma_kend_own_form_i(dk.s, ck, i);
    assert(mc.2 == mk.2);
    lemma_kend_skip_keep(dc.s, cc, 0);
    lemma_kend_skip_keep(dk.s, ck, 0);
    lemma_cell3(dc1.s.cell);
    lemma_cell3(dk1.s.cell);
    lemma_ci_skip_rel(dc, dk, cc, ck, 0);
    assert(kraw2(dc1.s.w)) by {
        reveal(kslot);
    }
    lemma_capply_code_w(dc1, dk1, mc.0, mc.1, mk.0, mk.1, mc.2);
    lemma_capply_slot_w(dc1, dk1, mc.0, mc.1, mk.0, mk.1, mc.2, j);
    let rc = kapply(dc1.s, mc.0, mc.1, mc.2);
    let rk = kapply(dk1.s, mk.0, mk.1, mk.2);
    let ec = kend_plan(dc.s, cc).ends;
    let ek = kend_plan(dk.s, ck).ends;
    let b = kbit(j);
    assert(b == 1u8 || b == 2u8) by {
        reveal(kslot);
        assert(kbit(0) == 1u8 && kbit(1) == 2u8);
    }
    assert((ec & b != 0u8) == (ek & b != 0u8)) by (bit_vector)
        requires
            ec & 3u8 == ek & 3u8,
            b == 1u8 || b == 2u8,
    ;
    let end = ec & b != 0u8;
    if end {
        let ki = kbit(i);
        assert(ec & 3u8 == ki);
        assert((ki & b) != 0u8) by (bit_vector)
            requires
                ec & 3u8 == ki,
                ec & b != 0u8,
                b == 1u8 || b == 2u8,
        ;
        lemma_kbit_pair(i, j);
        lemma_kapply_chosen(dc1.s, mc.0, mc.1, mc.2, i);
        lemma_kend_skip_wt(dc.s, cc, i);
    }
    lemma_crel_vw_unprotect(kslot(rc.1, j), kslot(rk.1, j), end, clive(dk, dc.hold[j]),
        dc.hold[j], dk.hold[j]);
}

/// `kunprotect` keeps the places and every flag.
pub proof fn lemma_kunprotect_keep(s: KState, e: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        kslot_place(kslot(s, j), kslot(kunprotect(s, e), j)),
        kunprotect(s, e).lost == s.lost && kunprotect(s, e).tree_count == s.tree_count,
        kunprotect(s, e).tree_older == s.tree_older,
        kunprotect(s, e).expose_slots == s.expose_slots && kunprotect(s, e).exposed_values
            == s.exposed_values,
        kunprotect(s, e).cell == s.cell,
        kunprotect(s, e).tracked_object_id == s.tracked_object_id && kunprotect(s,
            e).tracked_offset == s.tracked_offset,
        kunprotect(s, e).unknown_exposed == s.unknown_exposed,
{
    lemma_kunprotect_j(s, e, j);
}

/// The skipped-end bookkeeping keeps the places and every flag.
pub proof fn lemma_kend_skip_keep(s: KState, c: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        kslot_place(kslot(s, j), kslot(kend_skip(s, c), j)),
        kend_skip(s, c).lost == s.lost && kend_skip(s, c).tree_count == s.tree_count,
        kend_skip(s, c).tree_older == s.tree_older,
        kend_skip(s, c).expose_slots == s.expose_slots && kend_skip(s, c).exposed_values
            == s.exposed_values,
        kend_skip(s, c).cell == s.cell,
        kend_skip(s, c).tracked_object_id == s.tracked_object_id && kend_skip(s,
            c).tracked_offset == s.tracked_offset,
        kend_skip(s, c).unknown_exposed == s.unknown_exposed,
{
    hide(kend_plan);
    lemma_kend_skip_j(s, c, j);
}

/// The protector end changes no slot's place and none of the flags `crel_i` compares.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_kend_keep_i(s: KState, c: u8, j: int)
    requires
        !s.lost,
        0 <= j < 6,
    ensures
        kslot_place(kslot(s, j), kslot(kend(s, c).1, j)),
        kend(s, c).1.lost == s.lost && kend(s, c).1.tree_count == s.tree_count,
        kend(s, c).1.tree_older == s.tree_older,
        kend(s, c).1.expose_slots == s.expose_slots && kend(s, c).1.exposed_values
            == s.exposed_values,
        kend(s, c).1.cell == s.cell,
        kend(s, c).1.tracked_object_id == s.tracked_object_id && kend(s, c).1.tracked_offset
            == s.tracked_offset,
        kend(s, c).1.unknown_exposed == s.unknown_exposed,
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(kend_skip);
    hide(kend_acc);
    hide(kend_plan);
    lemma_kend_parts(s, c);
    let p = kend_plan(s, c);
    let s1 = kend_skip(s, c);
    let a = kend_acc(s, s1, c);
    let r = kapply(s1, a.local, a.foreign, a.go && a.is_write);
    lemma_kend_skip_keep(s, c, j);
    lemma_kapply_kshape(s1, a.local, a.foreign, a.go && a.is_write);
    lemma_kapply_flags(s1, a.local, a.foreign, a.go && a.is_write);
    lemma_kapply_track(s1, a.local, a.foreign, a.go && a.is_write);
    lemma_kunprotect_keep(r.1, p.ends, j);
    assert(kslot_place(kslot(s1, j), kslot(r.1, j))) by {
        assert(kslot(s1, j) == (if j == 0 { s1.w } else if j == 1 { s1.t } else if j == 2 { s1.e1 }
            else if j == 3 { s1.e2 } else if j == 4 { s1.e3 } else { s1.e4 }));
    }
}

/// `kapply` keeps the tracked byte, `tree_older` and `unknown_exposed`.
pub proof fn lemma_kapply_track(s: KState, l: u8, f: u8, wr: bool)
    ensures
        kapply(s, l, f, wr).1.tracked_object_id == s.tracked_object_id,
        kapply(s, l, f, wr).1.tracked_offset == s.tracked_offset,
        kapply(s, l, f, wr).1.tree_older == s.tree_older,
        kapply(s, l, f, wr).1.unknown_exposed == s.unknown_exposed,
{
    hide(step_fn);
    hide(check_fn);
}

/// A protector end that applies no access: its verdict is `OK` (unless the end is an orphan)
/// and it only does the skipped-end bookkeeping and unprotects its slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_kend_noacc(s: KState, c: u8)
    requires
        !s.lost,
        !kend_acc(s, kend_skip(s, c), c).applies,
        !(kend_plan(s, c).below != 0 && kend_plan(s, c).kind == 1 && kend_plan(s, c).ends == 0),
    ensures
        kend(s, c).0 == WATCHED_OK,
        kend(s, c).1 == kunprotect(kend_skip(s, c), kend_plan(s, c).ends),
{
    hide(kend_plan);
    hide(kend_skip);
    hide(kunprotect);
    lemma_kend_parts(s, c);
    let s1 = kend_skip(s, c);
    let a = kend_acc(s, s1, c);
    assert(!a.go && !a.in_wild_tree && !a.many && a.local == 0u8 && a.foreign == 0u8);
    lemma_kapply_zero(s1);
}

/// Whether the end of `c` applies its access in `s`: that of `W`'s or `T`'s own reference.
pub proof fn lemma_kend_applies(s: KState, c: u8)
    ensures
        kend_acc(s, kend_skip(s, c), c).applies == ((kend_plan(s, c).is_w && kapplies(s, 0)) || (
            kend_plan(s, c).is_t && kapplies(s, 1))),
{
    hide(kskip_slot);
    hide(kend_plan);
    lemma_kend_skip_j(s, c, 0);
    lemma_kend_skip_j(s, c, 1);
    reveal(kskip_slot);
}

/// An end with no access, on `W` or `T` (slot `j`): the skipped-end bookkeeping, and the
/// unprotect if `j` is the end's slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_kend_noacc_j(s: KState, c: u8, j: int)
    requires
        !s.lost,
        0 <= j < 2,
        !kend_acc(s, kend_skip(s, c), c).applies,
        !(kend_plan(s, c).below != 0 && kend_plan(s, c).kind == 1 && kend_plan(s, c).ends == 0),
    ensures
        kend(s, c).0 == WATCHED_OK,
        kslot(kend(s, c).1, j) == unprotect_fn(kskip_slot(kslot(s, j), kend_plan(s, c).skipped
            && s.cell & kbit(j) == 0u8, kend_plan(s, c).below & kbit(j) != 0u8, kend_plan(s,
            c).wild_slots & kbit(j) != 0u8), kend_plan(s, c).ends & kbit(j) != 0u8),
{
    hide(kend);
    hide(kend_plan);
    hide(kend_skip);
    hide(kend_acc);
    hide(kunprotect);
    hide(kskip_slot);
    hide(unprotect_fn);
    lemma_kend_noacc(s, c);
    lemma_kunprotect_j(kend_skip(s, c), kend_plan(s, c).ends, j);
    lemma_kend_skip_j(s, c, j);
}

/// A skipped end's bookkeeping and an unprotect, alike on both runs' slot: the relation stays.
pub proof fn lemma_crel_vw_skip_both(x: WatchedSlot, y: WatchedSlot, live: bool, hc: nat, hk: nat,
    sx: bool, ax: bool, wx: bool, sy: bool, ay: bool, wy: bool, e: bool)
    requires
        crel_vw(x, y, live, hc, hk),
    ensures
        crel_vw(unprotect_fn(kskip_slot(x, sx, ax, wx), e), unprotect_fn(kskip_slot(y, sy, ay, wy),
            e), live, hc, hk),
{
}

/// A skipped end's bookkeeping and an unprotect on the instance's slot only, which the check
/// does not hold if the unprotect applies: the relation stays.
pub proof fn lemma_crel_vw_skip_one(x: WatchedSlot, y: WatchedSlot, live: bool, hc: nat, hk: nat,
    sx: bool, ax: bool, wx: bool, e: bool)
    requires
        crel_vw(x, y, live, hc, hk),
        e ==> !live,
    ensures
        crel_vw(unprotect_fn(kskip_slot(x, sx, ax, wx), e), y, live, hc, hk),
{
}

/// The end of a tag that is no live own reference of `W` or `T`, in the two runs: neither does
/// an access; `W` and `T` keep their relation.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_ci_end_noacc(a: AbsState, dc: XDrv, dk: XDrv, t: nat, j: int)
    requires
        cctx_i(a, dc),
        crel_i(a, dc, dk),
        t < dc.tags.len(),
        0 <= j < 2,
        !dk.s.lost,
        kend(dk.s, dk.tags[t as int]).0 == WATCHED_OK,
        !kend_acc(dc.s, kend_skip(dc.s, dc.tags[t as int]), dc.tags[t as int]).applies,
        !(kend_plan(dc.s, dc.tags[t as int]).below != 0 && kend_plan(dc.s, dc.tags[t as int]).kind
            == 1 && kend_plan(dc.s, dc.tags[t as int]).ends == 0),
        !kend_acc(dk.s, kend_skip(dk.s, dk.tags[t as int]), dk.tags[t as int]).applies,
        kend_plan(dk.s, dk.tags[t as int]).ends & 3u8 == kend_plan(dc.s, dc.tags[t as int]).ends
            & 3u8 || dk.tags[t as int] == WATCHED_UNKNOWN_TAG,
        dk.tags[t as int] == WATCHED_UNKNOWN_TAG ==> kend_plan(dc.s, dc.tags[t as int]).ends
            & kbit(j) != 0u8 ==> !clive(dk, dc.hold[j]),
    ensures
        kend(dc.s, dc.tags[t as int]).0 == WATCHED_OK,
        crel_vw(kslot(kend(dc.s, dc.tags[t as int]).1, j), kslot(kend(dk.s, dk.tags[t as int]).1,
            j), clive(dk, dc.hold[j]), dc.hold[j], dk.hold[j]),
{
    hide(kend);
    hide(kend_plan);
    hide(kend_skip);
    hide(kend_acc);
    hide(kunprotect);
    hide(crel_vw);
    hide(crel_slotw);
    hide(crel_i);
    hide(cctx_i);
    hide(kskip_slot);
    hide(unprotect_fn);
    let c = dc.tags[t as int];
    let ck = dk.tags[t as int];
    lemma_ci_get(a, dc, dk, t);
    lemma_kend_noacc_j(dc.s, c, j);
    let pc = kend_plan(dc.s, c);
    let x = kslot(dc.s, j);
    let y = kslot(dk.s, j);
    assert(crel_slotw(dc, dk, j));
    let live = clive(dk, dc.hold[j]);
    assert(crel_vw(x, y, live, dc.hold[j], dk.hold[j])) by {
        reveal(crel_slotw);
    }
    if ck == WATCHED_UNKNOWN_TAG {
        lemma_kend_unknown_tag(dk.s);
        lemma_crel_vw_skip_one(x, y, live, dc.hold[j], dk.hold[j], pc.skipped && dc.s.cell & kbit(
            j) == 0u8, pc.below & kbit(j) != 0u8, pc.wild_slots & kbit(j) != 0u8, pc.ends & kbit(j)
            != 0u8);
    } else {
        lemma_kend_ok_parts(dk.s, ck);
        lemma_kend_noacc_j(dk.s, ck, j);
        let pk = kend_plan(dk.s, ck);
        let e = pc.ends;
        let f = pk.ends;
        let b = kbit(j);
        assert(b == 1u8 || b == 2u8) by {
            assert(kbit(0) == 1u8 && kbit(1) == 2u8);
        }
        assert((e & b != 0u8) == (f & b != 0u8)) by (bit_vector)
            requires
                e & 3u8 == f & 3u8,
                b == 1u8 || b == 2u8,
        ;
        lemma_crel_vw_skip_both(x, y, live, dc.hold[j], dk.hold[j], pc.skipped && dc.s.cell
            & kbit(j) == 0u8, pc.below & kbit(j) != 0u8, pc.wild_slots & kbit(j) != 0u8, pk.skipped
            && dk.s.cell & kbit(j) == 0u8, pk.below & kbit(j) != 0u8, pk.wild_slots & kbit(j)
            != 0u8, e & b != 0u8);
    }
}

/// `crel_i` gives `crel_res_i` of the unchanged states.
pub proof fn lemma_crel_res_i_refl(a: AbsState, dc: XDrv, dk: XDrv)
    requires
        crel_i(a, dc, dk),
    ensures
        crel_res_i(dc, dk, dc.s, dk.s),
{
    hide(crel_slotw);
    assert(XDrv { s: dc.s, ..dc } == dc);
    assert(XDrv { s: dk.s, ..dk } == dk);
    assert forall|j: int| 2 <= j < 6 && #[trigger] kslot(dk.s, j).chosen implies ksim_w(kslot(
        dc.s, j), kslot(dk.s, j)) by {
        assert(crel_eslotw(dc, dk, j));
    }
}

/// The end of a live own reference of slot `i` applies its access exactly when `i`'s does.
pub proof fn lemma_kend_applies_own(s: KState, c: u8, i: int)
    requires
        0 <= i < 6,
        kend_plan(s, c).ends & 3u8 == kbit(i) & 3u8,
    ensures
        kend_acc(s, kend_skip(s, c), c).applies == (i < 2 && kapplies(s, i)),
{
    hide(kend_plan);
    hide(kend_skip);
    hide(kend_acc);
    lemma_kend_applies(s, c);
    reveal(kend_plan);
    let e = kend_plan(s, c).ends;
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
    let k = kbit(i);
    assert((e & 1u8 != 0u8) == (k & 1u8 != 0u8) && (e & 2u8 != 0u8) == (k & 2u8 != 0u8))
        by (bit_vector)
        requires
            e & 3u8 == k & 3u8,
    ;
    assert(1u8 & 1u8 != 0u8 && 1u8 & 2u8 == 0u8 && 2u8 & 1u8 == 0u8 && 2u8 & 2u8 != 0u8 && 4u8
        & 1u8 == 0u8 && 4u8 & 2u8 == 0u8 && 8u8 & 1u8 == 0u8 && 8u8 & 2u8 == 0u8 && 16u8 & 1u8
        == 0u8 && 16u8 & 2u8 == 0u8 && 32u8 & 1u8 == 0u8 && 32u8 & 2u8 == 0u8) by (bit_vector);
}

/// A code of the instance is known or the unknown tag.
pub proof fn lemma_ccode_known_i(a: AbsState, dc: XDrv, t: nat)
    requires
        cctx_i(a, dc),
        t < a.count,
    ensures
        dc.tags[t as int] <= 0xCDu8 || dc.tags[t as int] == WATCHED_UNKNOWN_TAG,
{
    lemma_cctx_i_get(a, dc);
    assert(xtag_ok(a, dc, t));
}

/// The end in the two runs of a tag the check knows: `W` and `T` stay related.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_ci_end_live(a: AbsState, dc: XDrv, dk: XDrv, t: nat, j: int)
    requires
        cctx_i(a, dc),
        crel_i(a, dc, dk),
        t < dc.tags.len(),
        clive(dk, t),
        0 <= j < 2,
        !dk.s.lost,
        kend(dk.s, dk.tags[t as int]).0 == WATCHED_OK,
        kend_acc(dk.s, kend_skip(dk.s, dk.tags[t as int]), dk.tags[t as int]).applies
            ==> kend_plan(dk.s, dk.tags[t as int]).wild_slots == 0,
    ensures
        kend(dc.s, dc.tags[t as int]).0 == WATCHED_OK,
        crel_vw(kslot(kend(dc.s, dc.tags[t as int]).1, j), kslot(kend(dk.s, dk.tags[t as int]).1,
            j), clive(dk, dc.hold[j]), dc.hold[j], dk.hold[j]),
{
    hide(kend);
    hide(kend_plan);
    hide(kend_skip);
    hide(kend_acc);
    hide(crel_vw);
    hide(crel_slotw);
    hide(crel_i);
    hide(cctx_i);
    hide(cend_pre_i);
    let c = dc.tags[t as int];
    let ck = dk.tags[t as int];
    lemma_ci_get(a, dc, dk, t);
    lemma_cctx_i_get(a, dc);
    assert(t < a.count);
    lemma_kend_ok_parts(dk.s, ck);
    lemma_kend_ends_wt(a, dc, dk, t);
    lemma_ccode_known_i(a, dc, t);
    assert(c <= 0xCDu8) by {
        reveal(ccode_rel);
    }
    if 0x40u8 <= c < 0x80u8 {
        let i = lemma_kend_own(a, dc, t);
        lemma_kend_plan_own(dc.s, c, i);
        assert(kend_plan(dk.s, ck).ends & 3u8 == kbit(i) & 3u8);
        lemma_kend_applies_own(dk.s, ck, i);
        lemma_kend_applies_own(dc.s, c, i);
        if i < 2 {
            assert(kbit(i) & 3u8 == kbit(i)) by {
                assert(kbit(0) == 1u8 && kbit(1) == 2u8);
                assert(1u8 & 3u8 == 1u8 && 2u8 & 3u8 == 2u8) by (bit_vector);
            }
            reveal(kend_plan);
            assert(kapplies(dk.s, i) ==> kwild_slots(dk.s) == 0);
            reveal(cend_pre_i);
            assert(cend_pre_i(a, dc, dk, t, i));
            lemma_crel_kend_own_code_i(a, dc, dk, t, i);
            lemma_crel_kend_own_slot_i(a, dc, dk, t, i, j);
        } else {
            assert(kbit(i) & 3u8 == 0u8) by {
                assert(kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8 && kbit(5) == 32u8);
                assert(4u8 & 3u8 == 0u8 && 8u8 & 3u8 == 0u8 && 16u8 & 3u8 == 0u8 && 32u8 & 3u8
                    == 0u8) by (bit_vector);
            }
            assert(kbit(i) != 0u8) by {
                lemma_kbit_pair(i, i);
                lemma_kbit_nonzero(kbit(i), i);
            }
            lemma_ci_end_noacc(a, dc, dk, t, j);
        }
    } else {
        lemma_noown_plan(dc.s, c);
        reveal(kend_plan);
        lemma_kend_applies(dc.s, c);
        lemma_kend_applies(dk.s, ck);
        assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8 && 0u8 & 3u8 == 0u8) by (bit_vector);
        assert(kend_plan(dc.s, c).ends == 0u8);
        let ek = kend_plan(dk.s, ck).ends;
        assert(ek & 1u8 == 0u8 && ek & 2u8 == 0u8) by (bit_vector)
            requires
                ek & 3u8 == 0u8 & 3u8,
        ;
        lemma_ci_end_noacc(a, dc, dk, t, j);
    }
}

/// The end in the two runs of a tag the check does not know: the check does nothing, and the
/// instance does no access (the slot holding it, if `W` or `T`, is unprotected or not
/// initialized).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_ci_end_dead(a: AbsState, dc: XDrv, dk: XDrv, t: nat, j: int)
    requires
        cctx_i(a, dc),
        crel_i(a, dc, dk),
        t < dc.tags.len(),
        !clive(dk, t),
        0 <= j < 2,
        !dk.s.lost,
    ensures
        kend(dc.s, dc.tags[t as int]).0 == WATCHED_OK,
        crel_vw(kslot(kend(dc.s, dc.tags[t as int]).1, j), kslot(kend(dk.s, dk.tags[t as int]).1,
            j), clive(dk, dc.hold[j]), dc.hold[j], dk.hold[j]),
        kend(dk.s, dk.tags[t as int]) == (WATCHED_OK, dk.s),
{
    hide(kend);
    hide(kend_plan);
    hide(kend_skip);
    hide(kend_acc);
    hide(crel_vw);
    hide(crel_slotw);
    hide(crel_i);
    hide(cctx_i);
    let c = dc.tags[t as int];
    lemma_ci_get(a, dc, dk, t);
    lemma_cctx_i_get(a, dc);
    assert(dk.tags[t as int] == WATCHED_UNKNOWN_TAG);
    lemma_kend_unknown_tag(dk.s);
    lemma_kend_applies(dk.s, WATCHED_UNKNOWN_TAG);
    assert(!kend_acc(dk.s, kend_skip(dk.s, WATCHED_UNKNOWN_TAG), WATCHED_UNKNOWN_TAG).applies) by {
        reveal(kend_plan);
        assert(kbelow(WATCHED_UNKNOWN_TAG) == 0u8);
        assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8) by (bit_vector);
    }
    lemma_ccode_known_i(a, dc, t);
    if 0x40u8 <= c < 0x80u8 {
        let i = lemma_kend_own(a, dc, t);
        lemma_kend_plan_own(dc.s, c, i);
        assert(kend_plan(dc.s, c).ends & 3u8 == kbit(i) & 3u8);
        lemma_kend_applies_own(dc.s, c, i);
        if i < 2 {
            assert(crel_slotw(dc, dk, i));
            reveal(crel_slotw);
            reveal(crel_vw);
            assert(!kapplies(dc.s, i));
        }
        assert forall|j2: int| 0 <= j2 < 2 && kend_plan(dc.s, c).ends & #[trigger] kbit(j2)
            != 0u8 implies !clive(dk, dc.hold[j2]) by {
            lemma_kbit_pair(i, j2);
        }
        assert(kbit(i) != 0u8) by {
            lemma_kbit_pair(i, i);
            lemma_kbit_nonzero(kbit(i), i);
        }
    } else {
        reveal(kend_plan);
        if c <= 0xCDu8 {
            lemma_noown_plan(dc.s, c);
        }
        lemma_kend_applies(dc.s, c);
        assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8) by (bit_vector);
        if c == WATCHED_UNKNOWN_TAG {
            assert(kbelow(c) == 0u8);
        }
        assert(kend_plan(dc.s, c).ends == 0u8);
        lemma_kbit_nonzero(0u8, j);
    }
    lemma_ci_end_noacc(a, dc, dk, t, j);
}

/// The end in the two runs of tag `t` (or of no tag, `t` too large), as `cend_r` gives it for the
/// plain protector end; the check's passes.
pub open spec fn cend_pre2(a: AbsState, dc: XDrv, dk: XDrv, t: nat) -> bool {
    &&& cctx_i(a, dc)
    &&& crel_i(a, dc, dk)
    &&& cend_r(dk, t).0 == WATCHED_OK
    &&& t < dk.tags.len() ==> !dk.s.lost && (kend_acc(dk.s, kend_skip(dk.s, dk.tags[t as int]),
        dk.tags[t as int]).applies ==> kend_plan(dk.s, dk.tags[t as int]).wild_slots == 0)
}

/// The protector end of `t` in the two runs: the check's `OK` gives the instance's, and the
/// states stay related.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_ci_end(a: AbsState, dc: XDrv, dk: XDrv, t: nat)
    requires
        cend_pre2(a, dc, dk, t),
    ensures
        cend_r(dc, t).0 == WATCHED_OK,
        crel_res_i(dc, dk, cend_r(dc, t).1, cend_r(dk, t).1),
{
    hide(kend);
    hide(kend_plan);
    hide(kend_skip);
    hide(kend_acc);
    hide(crel_vw);
    hide(crel_slotw);
    hide(crel_i);
    hide(cctx_i);
    hide(kplace);
    lemma_ci_get(a, dc, dk, t);
    lemma_cctx_i_get(a, dc);
    if t < dc.tags.len() {
        let c = dc.tags[t as int];
        let ck = dk.tags[t as int];
        if clive(dk, t) {
            lemma_ci_end_live(a, dc, dk, t, 0);
            lemma_ci_end_live(a, dc, dk, t, 1);
        } else {
            lemma_ci_end_dead(a, dc, dk, t, 0);
            lemma_ci_end_dead(a, dc, dk, t, 1);
        }
        let sc = cend_r(dc, t).1;
        let sk = cend_r(dk, t).1;
        assert(!dc.s.lost);
        lemma_kend_kplace(dc.s, c);
        lemma_kend_kplace(dk.s, ck);
        lemma_kend_keep_i(dc.s, c, 0);
        lemma_kend_keep_i(dk.s, ck, 0);
        assert forall|j: int| 2 <= j < 6 && #[trigger] kslot(sk, j).chosen implies ksim_w(kslot(sc,
            j), kslot(sk, j)) by {
            reveal(kplace);
            lemma_kplace_j(dk.s, sk, j);
            lemma_ci_end_e(a, dc, dk, t, j);
        }
        reveal(crel_slotw);
        assert(kslot(sc, 0) == sc.w && kslot(sc, 1) == sc.t && kslot(dc.s, 0) == dc.s.w && kslot(
            dc.s, 1) == dc.s.t);
    } else {
        lemma_crel_res_i_refl(a, dc, dk);
    }
}

// ---------------------------------------------------------------------------------------------
// Protector ends on the exposure slots the check holds
// ---------------------------------------------------------------------------------------------

/// No two filled slots of the instance hold each other's tags as ancestors.
pub proof fn lemma_xanc_mutual(a: AbsState, dc: XDrv, i: int, j: int)
    requires
        cctx_i(a, dc),
        0 <= i < 6,
        0 <= j < 6,
        i != j,
        kslot(dc.s, i).chosen,
        kslot(dc.s, j).chosen,
    ensures
        !(kslot(dc.s, i).anc & kbit(j) != 0u8 && kslot(dc.s, j).anc & kbit(i) != 0u8),
{
    lemma_cctx_i_get(a, dc);
    lemma_xstr_get(a, dc);
    assert(xanc_ok(a, dc, i, j) && xanc_ok(a, dc, j, i) && xinj(dc, i, j));
    assert(xslot_ok(a, dc, i) && xslot_ok(a, dc, j));
    reveal(ti);
    if kslot(dc.s, i).anc & kbit(j) != 0u8 && kslot(dc.s, j).anc & kbit(i) != 0u8 {
        let hi = dc.hold[i];
        let hj = dc.hold[j];
        assert(a.nodes[hi].ancestors.contains(hj));
        assert(a.nodes[hj].ancestors.contains(hi));
        assert(hj <= hi && hi <= hj);
    }
}

/// A slot's ancestors name the slot itself.
pub proof fn lemma_xanc_self(a: AbsState, dc: XDrv, i: int)
    requires
        cctx_i(a, dc),
        0 <= i < 6,
        kslot(dc.s, i).chosen,
    ensures
        kslot(dc.s, i).anc & kbit(i) != 0u8,
{
    lemma_cctx_i_get(a, dc);
    lemma_xstr_get(a, dc);
    assert(xanc_ok(a, dc, i, i));
    assert(xslot_ok(a, dc, i));
    reveal(ti);
}

/// `lemma_kend_noacc_j` for any slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_kend_noacc_any_slot(s: KState, c: u8, j: int)
    requires
        !s.lost,
        0 <= j < 6,
        !kend_acc(s, kend_skip(s, c), c).applies,
        !(kend_plan(s, c).below != 0 && kend_plan(s, c).kind == 1 && kend_plan(s, c).ends == 0),
    ensures
        kend(s, c).0 == WATCHED_OK,
        kslot(kend(s, c).1, j) == unprotect_fn(kskip_slot(kslot(s, j), kend_plan(s, c).skipped
            && s.cell & kbit(j) == 0u8, kend_plan(s, c).below & kbit(j) != 0u8, kend_plan(s,
            c).wild_slots & kbit(j) != 0u8), kend_plan(s, c).ends & kbit(j) != 0u8),
{
    hide(kend);
    hide(kend_plan);
    hide(kend_skip);
    hide(kend_acc);
    hide(kunprotect);
    hide(kskip_slot);
    hide(unprotect_fn);
    lemma_kend_noacc(s, c);
    lemma_kunprotect_j(kend_skip(s, c), kend_plan(s, c).ends, j);
    lemma_kend_skip_j(s, c, j);
}

/// Two ends without an access that unprotect slot `j` alike keep `ksim_w` of it.
pub proof fn lemma_ksimw_noacc(x: WatchedSlot, y: WatchedSlot, sx: bool, ax: bool, wx: bool,
    sy: bool, ay: bool, wy: bool, e: bool)
    requires
        ksim_w(x, y),
    ensures
        ksim_w(unprotect_fn(kskip_slot(x, sx, ax, wx), e), unprotect_fn(kskip_slot(y, sy, ay, wy),
            e)),
{
}

/// The ends of the two runs of a tag whose end makes no access: on an exposure slot the check
/// holds, given the two runs unprotect it alike.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ci_end_noacc_e(dc: XDrv, dk: XDrv, c: u8, ck: u8, j: int)
    requires
        2 <= j < 6,
        !dc.s.lost && !dk.s.lost,
        ksim_w(kslot(dc.s, j), kslot(dk.s, j)),
        !kend_acc(dc.s, kend_skip(dc.s, c), c).applies,
        !(kend_plan(dc.s, c).below != 0 && kend_plan(dc.s, c).kind == 1 && kend_plan(dc.s, c).ends
            == 0),
        !kend_acc(dk.s, kend_skip(dk.s, ck), ck).applies,
        !(kend_plan(dk.s, ck).below != 0 && kend_plan(dk.s, ck).kind == 1 && kend_plan(dk.s,
            ck).ends == 0),
        (kend_plan(dc.s, c).ends & kbit(j) != 0u8) == (kend_plan(dk.s, ck).ends & kbit(j) != 0u8),
    ensures
        ksim_w(kslot(kend(dc.s, c).1, j), kslot(kend(dk.s, ck).1, j)),
{
    hide(kend);
    hide(kend_plan);
    hide(kend_skip);
    hide(kend_acc);
    hide(kskip_slot);
    hide(unprotect_fn);
    hide(ksim_w);
    lemma_kend_noacc_any_slot(dc.s, c, j);
    lemma_kend_noacc_any_slot(dk.s, ck, j);
    let pc = kend_plan(dc.s, c);
    let pk = kend_plan(dk.s, ck);
    lemma_ksimw_noacc(kslot(dc.s, j), kslot(dk.s, j), pc.skipped && dc.s.cell & kbit(j) == 0u8,
        pc.below & kbit(j) != 0u8, pc.wild_slots & kbit(j) != 0u8, pk.skipped && dk.s.cell & kbit(
        j) == 0u8, pk.below & kbit(j) != 0u8, pk.wild_slots & kbit(j) != 0u8, pc.ends & kbit(j)
        != 0u8);
}

/// The end masks agree on an exposure slot `j` the check holds, from the slots `i` and `j` alone.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cend_masks_bit(s1c: KState, s1k: KState, i: int, j: int, mkk: u8)
    requires
        0 <= i < 2,
        2 <= j < 6,
        kslot(s1k, i).anc == kslot(s1c, i).anc & mkk,
        mkk & kbit(j) != 0u8,
        kslot(s1c, j).chosen && kslot(s1k, j).chosen,
        kslot(s1c, j).anc == kslot(s1k, j).anc,
        (kslot(s1c, i).protected && kslot(s1c, i).initialized && kslot(s1c, i).valid) == (kslot(
            s1k, i).protected && kslot(s1k, i).initialized && kslot(s1k, i).valid),
    ensures
        (cend_masks(s1c, i).0 & kbit(j) != 0u8) == (cend_masks(s1k, i).0 & kbit(j) != 0u8),
        (cend_masks(s1c, i).1 & kbit(j) != 0u8) == (cend_masks(s1k, i).1 & kbit(j) != 0u8),
{
    hide(kholders);
    hide(kchosen);
    let x = kslot(s1c, i);
    let y = kslot(s1k, i);
    let b = kbit(j);
    let bi = kbit(i);
    let ax = x.anc;
    let ay = y.anc;
    assert(b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8) by {
        assert(kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8 && kbit(5) == 32u8);
    }
    assert((ax & b != 0u8) == (ay & b != 0u8)) by (bit_vector)
        requires
            ay == ax & mkk,
            mkk & b != 0u8,
            b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
    ;
    lemma_kholders_j(s1c, bi, j);
    lemma_kholders_j(s1k, bi, j);
    lemma_kmasks_j(s1c, j);
    lemma_kmasks_j(s1k, j);
    lemma_kbit_pair(i, j);
    let cc1 = kchosen(s1c);
    let ck1 = kchosen(s1k);
    let hc = kholders(s1c, bi);
    let hk = kholders(s1k, bi);
    assert(((cc1 & !ax & !(hc & !bi)) & b != 0u8) == (cc1 & b != 0u8 && ax & b == 0u8 && !(hc & b
        != 0u8 && bi & b == 0u8))) by (bit_vector)
        requires
            b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
    ;
    assert(((ck1 & !ay & !(hk & !bi)) & b != 0u8) == (ck1 & b != 0u8 && ay & b == 0u8 && !(hk & b
        != 0u8 && bi & b == 0u8))) by (bit_vector)
        requires
            b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
    ;
    assert((0u8 & b) == 0u8) by (bit_vector);
}

/// The end masks of the two runs agree on an exposure slot the check holds.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cend_masks_e(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int, j: int)
    requires
        cend_pre_i(a, dc, dk, t, i),
        2 <= j < 6,
        kslot(dk.s, j).chosen,
    ensures
        ({
            let s1c = kend_skip(dc.s, dc.tags[t as int]);
            let s1k = kend_skip(dk.s, dk.tags[t as int]);
            let mc = cend_masks(s1c, i);
            let mk = cend_masks(s1k, i);
            &&& (mc.0 & kbit(j) != 0u8) == (mk.0 & kbit(j) != 0u8)
            &&& (mc.1 & kbit(j) != 0u8) == (mk.1 & kbit(j) != 0u8)
            &&& mc.2 == mk.2
        }),
{
    hide(crel_slotw);
    hide(ksim_w);
    hide(kholders);
    hide(kchosen);
    hide(crel_i);
    hide(cctx_i);
    hide(kend_skip);
    hide(cend_pre_i);
    hide(kmk);
    hide(cend_masks);
    hide(kskip_slot);
    let cc = dc.tags[t as int];
    let ck = dk.tags[t as int];
    lemma_cend_pre_i_get(a, dc, dk, t, i);
    lemma_cend_masks_i(a, dc, dk, t, i);
    assert(crel_i(a, dc, dk) && 0 <= i < 2 && kslot(dc.s, i).chosen && clive(dk, t) && dc.hold[i]
        == t) by {
        reveal(cend_pre_i);
    }
    lemma_ci_get(a, dc, dk, t);
    assert(crel_eslotw(dc, dk, j));
    let s1c = kend_skip(dc.s, cc);
    let s1k = kend_skip(dk.s, ck);
    lemma_kend_skip_j(dc.s, cc, i);
    lemma_kend_skip_j(dk.s, ck, i);
    lemma_kend_skip_j(dc.s, cc, j);
    lemma_kend_skip_j(dk.s, ck, j);
    lemma_ci_skip_rel(dc, dk, cc, ck, i);
    assert(kslot(dk.s, i).chosen && ksim_w(kslot(s1c, i), kslot(s1k, i))) by {
        reveal(crel_slotw);
    }
    assert(kslot(dk.s, i).anc == kslot(dc.s, i).anc & kmk(dk.s));
    reveal(kskip_slot);
    reveal(ksim_w);
    lemma_kmk_bit(dk.s, j);
    lemma_cend_masks_bit(s1c, s1k, i, j, kmk(dk.s));
}

/// The end of a live own reference of `W` or `T` (slot `i`) unprotects no exposure slot the
/// check holds, in either run.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_kend_keeps_exposure_slots(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int,
    j: int)
    requires
        cend_pre_i(a, dc, dk, t, i),
        2 <= j < 6,
        kslot(dk.s, j).chosen,
        kend(dk.s, dk.tags[t as int]).0 == WATCHED_OK,
    ensures
        kend_plan(dc.s, dc.tags[t as int]).ends & kbit(j) == 0u8,
        kend_plan(dk.s, dk.tags[t as int]).ends & kbit(j) == 0u8,
{
    hide(kend);
    hide(crel_vw);
    hide(crel_slotw);
    hide(cend_pre_i);
    hide(kend_skip);
    hide(ksim_w);
    hide(kmk);
    hide(kslot_of);
    hide(crel_i);
    hide(cctx_i);
    let cc = dc.tags[t as int];
    let ck = dk.tags[t as int];
    let pc = kend_plan(dc.s, cc);
    let pk = kend_plan(dk.s, ck);
    lemma_cend_pre_i_get(a, dc, dk, t, i);
    assert(cctx_i(a, dc) && crel_i(a, dc, dk) && 0 <= i < 2 && kslot(dc.s, i).chosen && dc.hold[i]
        == t && clive(dk, t) && kslot_of(dc.s, kbelow(cc)) == kbit(i) && 0x40u8 <= cc < 0x80u8
        && kbelow(cc) != 0u8) by {
        reveal(cend_pre_i);
    }
    lemma_ci_get(a, dc, dk, t);
    assert(crel_eslotw(dc, dk, j));
    assert(kslot(dk.s, i).chosen) by {
        assert(crel_slotw(dc, dk, i)) by {
            assert(i == 0 || i == 1);
        }
        reveal(crel_slotw);
        reveal(crel_vw);
    }
    lemma_kend_plan_own(dc.s, cc, i);
    lemma_kend_ok_parts(dk.s, ck);
    lemma_kend_ends_wt(a, dc, dk, t);
    let b = kbit(j);
    lemma_kbit_pair(i, j);
    assert(pc.ends & b == 0u8);
    assert(pk.ends & b == 0u8) by {
        if pk.ends & b != 0u8 {
            // The check's own slot `i` and slot `j` would have the same ancestors.
            assert(pk.ends == (if pk.below != 0 && pk.kind == 1 { kslot_of(dk.s, pk.below) } else {
                0u8
            }));
            assert(pk.below != 0 && pk.kind == 1) by {
                lemma_kbit_nonzero(0u8, j);
            }
            lemma_kslot_of_j(dk.s, pk.below, j);
            lemma_kslot_of_j(dk.s, pk.below, i);
            assert(kslot(dk.s, j).anc == pk.below);
            assert(pk.ends & 3u8 == kbit(i));
            assert(kbit(0) == 1u8 && kbit(1) == 2u8);
            assert(kslot(dk.s, i).anc == pk.below) by {
                let e = pk.ends;
                let bi = kbit(i);
                assert(e & 3u8 == bi && (bi == 1u8 || bi == 2u8) ==> e & bi != 0u8) by (bit_vector);
            }
            // So, in the instance, slot `i`'s ancestors name `j`, and `j`'s name `i`.
            let mkk = kmk(dk.s);
            lemma_kmk_bit(dk.s, j);
            lemma_kmk_bit(dk.s, i);
            let ai = kslot(dc.s, i).anc;
            let aj = kslot(dc.s, j).anc;
            assert(kslot(dk.s, i).anc == ai & mkk);
            assert(kslot(dk.s, j).anc == aj);
            lemma_xanc_self(a, dc, i);
            lemma_xanc_self(a, dc, j);
            let bi = kbit(i);
            assert(bi == 1u8 || bi == 2u8);
            assert(b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8) by {
                assert(kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8 && kbit(5) == 32u8);
            }
            assert(ai & b != 0u8 && aj & bi != 0u8) by (bit_vector)
                requires
                    ai & mkk == aj,
                    aj & b != 0u8,
                    ai & bi != 0u8,
                    mkk & bi != 0u8,
                    mkk & b != 0u8,
                    bi == 1u8 || bi == 2u8,
                    b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
            ;
            lemma_xanc_mutual(a, dc, i, j);
        }
    }
}

/// The end of a live own reference of `W` or `T` (slot `i`) on an exposure slot the check holds.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_ci_end_own_e(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int, j: int)
    requires
        cend_pre_i(a, dc, dk, t, i),
        2 <= j < 6,
        kslot(dk.s, j).chosen,
        kend(dk.s, dk.tags[t as int]).0 == WATCHED_OK,
    ensures
        ksim_w(kslot(kend(dc.s, dc.tags[t as int]).1, j), kslot(kend(dk.s, dk.tags[t as int]).1,
            j)),
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(unprotect_fn);
    hide(crel_vw);
    hide(crel_slotw);
    hide(cend_masks);
    hide(cend_pre_i);
    hide(kend_skip);
    hide(ksim_w);
    hide(step_fn);
    hide(kskip_slot);
    hide(kmk);
    hide(kslot_of);
    let cc = dc.tags[t as int];
    let ck = dk.tags[t as int];
    lemma_cend_pre_i_get(a, dc, dk, t, i);
    lemma_crel_kend_own_code_i(a, dc, dk, t, i);
    lemma_cend_masks_e(a, dc, dk, t, i, j);
    assert(cctx_i(a, dc) && crel_i(a, dc, dk) && 0 <= i < 2 && kslot(dc.s, i).chosen && dc.hold[i]
        == t) by {
        reveal(cend_pre_i);
    }
    lemma_ci_get(a, dc, dk, t);
    assert(crel_eslotw(dc, dk, j));
    let s1c = kend_skip(dc.s, cc);
    let s1k = kend_skip(dk.s, ck);
    let mc = cend_masks(s1c, i);
    let mk = cend_masks(s1k, i);
    lemma_kend_own_j_i(dc.s, cc, i, j);
    lemma_kend_own_j_i(dk.s, ck, i, j);
    lemma_kend_own_form_i(dc.s, cc, i);
    lemma_kend_own_form_i(dk.s, ck, i);
    lemma_kend_skip_j(dc.s, cc, j);
    lemma_kend_skip_j(dk.s, ck, j);
    lemma_kapply_j(s1c, mc.0, mc.1, mc.2, j);
    lemma_kapply_j(s1k, mk.0, mk.1, mk.2, j);
    let pc = kend_plan(dc.s, cc);
    let pk = kend_plan(dk.s, ck);
    let x0 = kslot(dc.s, j);
    let y0 = kslot(dk.s, j);
    let x1 = kskip_slot(x0, pc.skipped && dc.s.cell & kbit(j) == 0u8, pc.below & kbit(j) != 0u8,
        pc.wild_slots & kbit(j) != 0u8);
    let y1 = kskip_slot(y0, pk.skipped && dk.s.cell & kbit(j) == 0u8, pk.below & kbit(j) != 0u8,
        pk.wild_slots & kbit(j) != 0u8);
    lemma_ksimw_skip(x0, y0, pc.skipped && dc.s.cell & kbit(j) == 0u8, pc.below & kbit(j) != 0u8,
        pc.wild_slots & kbit(j) != 0u8, pk.skipped && dk.s.cell & kbit(j) == 0u8, pk.below & kbit(
        j) != 0u8, pk.wild_slots & kbit(j) != 0u8);
    assert(x1.chosen == y1.chosen) by {
        reveal(ksim_w);
        reveal(kskip_slot);
    }
    // The same step: both runs report `OK`, the masks and `Cell` bits agree.
    assert(kend(dc.s, cc).0 == WATCHED_OK);
    assert(s1c.cell == dc.s.cell && s1k.cell == dk.s.cell);
    let b = kbit(j);
    let okc = kapply(s1c, mc.0, mc.1, mc.2).0 == WATCHED_OK;
    let okk = kapply(s1k, mk.0, mk.1, mk.2).0 == WATCHED_OK;
    assert(okc && okk);
    lemma_ksimw_step(x1, y1, x1.chosen && mc.0 & b != 0u8 && dc.s.cell & b == 0u8 && okc,
        x1.chosen && mc.1 & b != 0u8 && dc.s.cell & b == 0u8 && okc, mc.2);
    // Neither run's end unprotects slot `j`.
    assert(pc.ends == kbit(i)) by {
        assert(kslot_of(dc.s, kbelow(cc)) == kbit(i) && 0x40u8 <= cc < 0x80u8 && kbelow(cc) != 0u8)
            by {
            reveal(cend_pre_i);
        }
        lemma_kend_plan_own(dc.s, cc, i);
    }
    lemma_kend_keeps_exposure_slots(a, dc, dk, t, i, j);
    let b = kbit(j);
    assert(pc.ends & b == 0u8 && pk.ends & b == 0u8);
    lemma_ksimw_unprotect(kslot(kapply(s1c, mc.0, mc.1, mc.2).1, j), kslot(kapply(s1k, mk.0, mk.1,
        mk.2).1, j), false);
    assert(unprotect_fn(kslot(kapply(s1c, mc.0, mc.1, mc.2).1, j), false) == kslot(kapply(s1c,
        mc.0, mc.1, mc.2).1, j)) by {
        reveal(unprotect_fn);
    }
    assert(unprotect_fn(kslot(kapply(s1k, mk.0, mk.1, mk.2).1, j), false) == kslot(kapply(s1k,
        mk.0, mk.1, mk.2).1, j)) by {
        reveal(unprotect_fn);
    }
}

/// The own reference of an exposure slot that the instance's end of `t` unprotects, in the two
/// runs: an exposure slot the check holds is unprotected alike, and neither run accesses.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_ci_end_eown_e(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int, j: int)
    requires
        cctx_i(a, dc),
        crel_i(a, dc, dk),
        t < dc.tags.len(),
        clive(dk, t),
        !dk.s.lost,
        kend(dk.s, dk.tags[t as int]).0 == WATCHED_OK,
        2 <= i < 6,
        kslot(dc.s, i).chosen && dc.hold[i] == t,
        kslot_of(dc.s, kbelow(dc.tags[t as int])) == kbit(i),
        kslot(dc.s, i).anc == kbelow(dc.tags[t as int]),
        0x40u8 <= dc.tags[t as int] < 0x80u8,
        kbelow(dc.tags[t as int]) != 0u8,
        2 <= j < 6,
        kslot(dk.s, j).chosen,
    ensures
        ksim_w(kslot(kend(dc.s, dc.tags[t as int]).1, j), kslot(kend(dk.s, dk.tags[t as int]).1,
            j)),
{
    hide(kend);
    hide(kend_plan);
    hide(kend_skip);
    hide(kend_acc);
    hide(crel_i);
    hide(cctx_i);
    hide(ksim_w);
    hide(kslot_of);
    hide(kmk);
    hide(ccode_rel);
    let c = dc.tags[t as int];
    let ck = dk.tags[t as int];
    lemma_ci_get(a, dc, dk, t);
    lemma_cctx_i_get(a, dc);
    assert(crel_eslotw(dc, dk, j));
    lemma_kend_plan_own(dc.s, c, i);
    let pc = kend_plan(dc.s, c);
    let pk = kend_plan(dk.s, ck);
    assert(pc.ends == kbit(i) && !pc.is_w && !pc.is_t);
    // No access: the end's slot is an exposure slot in both runs.
    lemma_kend_applies(dc.s, c);
    lemma_kend_ok_parts(dk.s, ck);
    lemma_kend_ends_wt(a, dc, dk, t);
    assert(pk.ends & 3u8 == pc.ends & 3u8);
    assert(kbit(i) & 3u8 == 0u8) by {
        assert(kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8 && kbit(5) == 32u8);
        assert(4u8 & 3u8 == 0u8 && 8u8 & 3u8 == 0u8 && 16u8 & 3u8 == 0u8 && 32u8 & 3u8 == 0u8) by (
        bit_vector);
    }
    assert(!pk.is_w && !pk.is_t) by {
        reveal(kend_plan);
        let e = pk.ends;
        assert(e & 3u8 == 0u8 ==> e & 1u8 == 0u8 && e & 2u8 == 0u8) by (bit_vector);
    }
    lemma_kend_applies(dk.s, ck);
    assert(!(pc.below != 0 && pc.kind == 1 && pc.ends == 0)) by {
        lemma_kbit_pair(i, i);
        lemma_kbit_nonzero(kbit(i), i);
    }
    // The check unprotects slot `j` exactly when the instance does.
    reveal(ccode_rel);
    let b = kbit(j);
    lemma_kbit_pair(i, j);
    if i == j {
        // Slot `j` holds `t`, so the check's code of `t` is the slot's own reference, the
        // instance's.
        assert(kown_code(dk, j));
        assert(dk.hold[j] == dc.hold[j]);
        assert(ck == (0x40u8 | kslot(dk.s, j).anc));
        assert(kslot(dk.s, j).anc < 64) by {
            assert(kanc_closed(dk.s));
            let x = kslot(dk.s, j).anc;
            let ch = kchosen(dk.s);
            assert(ch < 64) by {
                reveal(kchosen);
                lemma_m6_bit6(dk.s.w.chosen, dk.s.t.chosen, dk.s.e1.chosen, dk.s.e2.chosen,
                    dk.s.e3.chosen, dk.s.e4.chosen);
            }
            assert(x & !ch == 0u8 && ch < 64 ==> x < 64) by (bit_vector);
        }
        let x = kslot(dk.s, j).anc;
        assert(0x40u8 <= 0x40u8 | x && 0x40u8 | x < 0x80u8 && kbelow(0x40u8 | x) == x) by {
            assert(x < 64 ==> 0x40u8 <= 0x40u8 | x && 0x40u8 | x < 0x80u8 && (0x40u8 | x) & 63u8
                == x) by (bit_vector);
        }
        assert(!kown_w(dc.s, c) && !kown_t(dc.s, c)) by {
            reveal(kslot_of);
            lemma_kbit_pair(i, 0);
            lemma_kbit_pair(i, 1);
            assert(kbit(0) == 1u8 && kbit(1) == 2u8);
        }
        assert(ck == c);
        assert(pk.ends == kslot_of(dk.s, kbelow(c))) by {
            reveal(kend_plan);
        }
        assert(pk.ends & b != 0u8) by {
            lemma_kslot_of_j(dk.s, kbelow(c), j);
        }
    } else {
        assert(pc.ends & b == 0u8);
        assert(pk.ends & b == 0u8) by {
            if pk.ends & b != 0u8 {
                assert(pk.below != 0 && pk.kind == 1) by {
                    reveal(kend_plan);
                    lemma_kbit_nonzero(0u8, j);
                }
                assert(0x40u8 <= ck < 0x80u8) by {
                    reveal(kend_plan);
                    assert(ck <= 0xCDu8 && ck >> 6u8 == 1u8 ==> 0x40u8 <= ck && ck < 0x80u8) by (
                    bit_vector);
                }
                assert(!kown_w(dc.s, c) && !kown_t(dc.s, c)) by {
                    reveal(kslot_of);
                    lemma_kbit_pair(i, 0);
                    lemma_kbit_pair(i, 1);
                    assert(kbit(0) == 1u8 && kbit(1) == 2u8);
                }
                assert(ck == c);
                assert(pk.ends == kslot_of(dk.s, kbelow(c))) by {
                    reveal(kend_plan);
                }
                assert(kslot(dk.s, j).anc == kbelow(c)) by {
                    lemma_kslot_of_j(dk.s, kbelow(c), j);
                }
                // Then slots `i` and `j` of the instance have the same ancestors.
                assert(kslot(dc.s, j).anc == kslot(dc.s, i).anc);
                lemma_xanc_self(a, dc, i);
                lemma_xanc_self(a, dc, j);
                lemma_xanc_mutual(a, dc, i, j);
            }
        }
    }
    lemma_ci_end_noacc_e(dc, dk, c, ck, j);
}

/// The end of `t` on an exposure slot the check holds, when the instance's code of `t` is no
/// slot's own reference, or the check does not know `t`: neither run accesses or unprotects it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_ci_end_other_e(a: AbsState, dc: XDrv, dk: XDrv, t: nat, j: int)
    requires
        cctx_i(a, dc),
        crel_i(a, dc, dk),
        t < dc.tags.len(),
        !dk.s.lost,
        kend(dk.s, dk.tags[t as int]).0 == WATCHED_OK,
        !(0x40u8 <= dc.tags[t as int] < 0x80u8) || !clive(dk, t),
        clive(dk, t) ==> dc.tags[t as int] <= 0xCDu8,
        2 <= j < 6,
        kslot(dk.s, j).chosen,
    ensures
        kend(dc.s, dc.tags[t as int]).0 == WATCHED_OK,
        ksim_w(kslot(kend(dc.s, dc.tags[t as int]).1, j), kslot(kend(dk.s, dk.tags[t as int]).1,
            j)),
{
    hide(kend);
    hide(kend_plan);
    hide(kend_skip);
    hide(kend_acc);
    hide(crel_i);
    hide(cctx_i);
    hide(ksim_w);
    hide(kslot_of);
    hide(ccode_rel);
    hide(crel_vw);
    hide(crel_slotw);
    let c = dc.tags[t as int];
    let ck = dk.tags[t as int];
    lemma_ci_get(a, dc, dk, t);
    lemma_cctx_i_get(a, dc);
    assert(crel_eslotw(dc, dk, j));
    let pc = kend_plan(dc.s, c);
    let b = kbit(j);
    if !clive(dk, t) {
        // The check does nothing; the instance's end makes no access, and slot `j` does not hold
        // `t` (the check knows the tag it holds).
        assert(ck == WATCHED_UNKNOWN_TAG);
        lemma_kend_unknown_tag(dk.s);
        lemma_ccode_known_i(a, dc, t);
        if 0x40u8 <= c < 0x80u8 {
            let i = lemma_kend_own(a, dc, t);
            lemma_kend_plan_own(dc.s, c, i);
            lemma_kend_applies_own(dc.s, c, i);
            if i < 2 {
                assert(crel_slotw(dc, dk, i));
                reveal(crel_slotw);
                reveal(crel_vw);
                assert(!kapplies(dc.s, i));
            }
            assert(i != j) by {
                if i == j {
                    assert(dc.hold[j] == t);
                    assert(clive(dk, dc.hold[j]));
                }
            }
            lemma_kbit_pair(i, j);
            assert(kbit(i) != 0u8) by {
                lemma_kbit_pair(i, i);
                lemma_kbit_nonzero(kbit(i), i);
            }
        } else {
            reveal(kend_plan);
            if c <= 0xCDu8 {
                lemma_noown_plan(dc.s, c);
            }
            lemma_kend_applies(dc.s, c);
            assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8) by (bit_vector);
            if c == WATCHED_UNKNOWN_TAG {
                assert(kbelow(c) == 0u8);
            }
            assert(pc.ends == 0u8);
            lemma_kbit_nonzero(0u8, j);
        }
        lemma_kend_noacc_any_slot(dc.s, c, j);
        let x = kslot(dc.s, j);
        assert(pc.ends & b == 0u8);
        assert(ksim_w(unprotect_fn(kskip_slot(x, pc.skipped && dc.s.cell & b == 0u8, pc.below & b
            != 0u8, pc.wild_slots & b != 0u8), false), kslot(dk.s, j))) by {
            reveal(ksim_w);
        }
    } else {
        // No own reference in either run.
        reveal(ccode_rel);
        assert(!kown_w(dc.s, c) && !kown_t(dc.s, c));
        assert(!(0x40u8 <= ck < 0x80u8));
        lemma_noown_plan(dc.s, c);
        lemma_noown_plan(dk.s, ck);
        assert(pc.ends == 0u8 && kend_plan(dk.s, ck).ends == 0u8) by {
            reveal(kend_plan);
        }
        lemma_kend_applies(dc.s, c);
        lemma_kend_applies(dk.s, ck);
        assert(!pc.is_w && !pc.is_t && !kend_plan(dk.s, ck).is_w && !kend_plan(dk.s, ck).is_t) by {
            reveal(kend_plan);
            assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8) by (bit_vector);
        }
        lemma_kbit_nonzero(0u8, j);
        assert(!(pc.below != 0 && pc.kind == 1 && pc.ends == 0) && !(kend_plan(dk.s, ck).below != 0
            && kend_plan(dk.s, ck).kind == 1 && kend_plan(dk.s, ck).ends == 0)) by {
            reveal(kend_plan);
        }
        lemma_ci_end_noacc_e(dc, dk, c, ck, j);
        lemma_kend_noacc_any_slot(dc.s, c, j);
    }
}

/// The protector end of `t` in the two runs, on an exposure slot the check holds.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_ci_end_e(a: AbsState, dc: XDrv, dk: XDrv, t: nat, j: int)
    requires
        cend_pre2(a, dc, dk, t),
        t < dc.tags.len(),
        2 <= j < 6,
        kslot(dk.s, j).chosen,
    ensures
        ksim_w(kslot(cend_r(dc, t).1, j), kslot(cend_r(dk, t).1, j)),
{
    hide(kend);
    hide(kend_plan);
    hide(kend_skip);
    hide(kend_acc);
    hide(crel_i);
    hide(cctx_i);
    hide(ksim_w);
    hide(ccode_rel);
    hide(cend_pre_i);
    lemma_ci_get(a, dc, dk, t);
    lemma_cctx_i_get(a, dc);
    let c = dc.tags[t as int];
    let ck = dk.tags[t as int];
    assert(!dk.s.lost && kend(dk.s, ck).0 == WATCHED_OK);
    if clive(dk, t) {
        lemma_ccode_known_i(a, dc, t);
        assert(c <= 0xCDu8) by {
            reveal(ccode_rel);
        }
        if 0x40u8 <= c < 0x80u8 {
            let i = lemma_kend_own(a, dc, t);
            if i < 2 {
                lemma_kend_plan_own(dc.s, c, i);
                lemma_kend_ok_parts(dk.s, ck);
                lemma_kend_ends_wt(a, dc, dk, t);
                assert(kend_plan(dk.s, ck).ends & 3u8 == kbit(i) & 3u8);
                assert(kbit(i) & 3u8 == kbit(i)) by {
                    assert(kbit(0) == 1u8 && kbit(1) == 2u8);
                    assert(1u8 & 3u8 == 1u8 && 2u8 & 3u8 == 2u8) by (bit_vector);
                }
                lemma_kend_applies_own(dk.s, ck, i);
                reveal(kend_plan);
                assert(kapplies(dk.s, i) ==> kwild_slots(dk.s) == 0);
                assert(cend_pre_i(a, dc, dk, t, i)) by {
                    reveal(cend_pre_i);
                }
                lemma_ci_end_own_e(a, dc, dk, t, i, j);
            } else {
                lemma_ci_end_eown_e(a, dc, dk, t, i, j);
            }
        } else {
            lemma_ci_end_other_e(a, dc, dk, t, j);
        }
    } else {
        lemma_ci_end_other_e(a, dc, dk, t, j);
    }
}

/// The protector end keeps the slots' places.
pub proof fn lemma_kend_kplace(s: KState, c: u8)
    requires
        !s.lost,
    ensures
        kplace(s, kend(s, c).1),
{
    hide(kend);
    assert forall|j: int| 0 <= j < 6 implies kslot_place(kslot(s, j), #[trigger] kslot(kend(s,
        c).1, j)) by {
        lemma_kend_keep_i(s, c, j);
    }
    lemma_kend_keep_i(s, c, 0);
    let s2 = kend(s, c).1;
    assert(kslot(s, 0) == s.w && kslot(s, 1) == s.t && kslot(s, 2) == s.e1 && kslot(s, 3) == s.e2
        && kslot(s, 4) == s.e3 && kslot(s, 5) == s.e4);
    assert(kslot(s2, 0) == s2.w && kslot(s2, 1) == s2.t && kslot(s2, 2) == s2.e1 && kslot(s2, 3)
        == s2.e2 && kslot(s2, 4) == s2.e3 && kslot(s2, 5) == s2.e4);
}

} // verus!
