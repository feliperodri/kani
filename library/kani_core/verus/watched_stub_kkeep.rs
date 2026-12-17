// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Keeps in the code theorem: the code's
//! keep (`fp_keep_new`, whose logic is `watched_fp_keep_new` of `aliasing_footprint_monitor.rs`)
//! on the `k`-slot monitor (`kkeep`) is the model's keep (`watched_stub_keep.rs`'s `kst`: `Keep`,
//! or for a `Cell` the source's tag) on the view, and `theorem_stub_sound_k` holds of Kani's runs
//! (`theorem_stub_sound_kcode_k`).
//!
//! The keep is a new borrow of the source, without its read (the footprint lists it), in the
//! tracked object, unprotected, whose choice is `W` or none (the pick); where it fills `W`,
//! `watched_lower` sets `W`'s node to the declared one.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::{Perm};
use crate::{WNode, K, wn_ok};
use crate::watched_impl::{WatchedSlot, WATCHED_OK, WATCHED_UNKNOWN_TAG, WATCHED_EXPOSED_TAG,
    WATCHED_OTHER_TAG};
use crate::watched_compose::{slot_node, slot_ok, slot_perm, wview, slot_inv};
use crate::watched_kspec::*;
use crate::watched_kcompose::*;
use crate::watched_stub::{SMon, SPtr, Own, SOut, Cfg, Stmt, Ch, get, sstep, run, plain, set, mk,
    skeep, decl_ok, Call, call_wf, prot_closed, stmts_ok, init_cfg, args_known, kani_fails, failed,
    seg_e, seg_a, seg_f, seg_p, lemma_run_append, lemma_prot_closed};
use crate::watched_stub_keep::{KItem, kst, seg_k, seg_r, keeps_wf, proof_ok_k, call_body_k,
    call_stub_k, theorem_stub_sound_k, call_ok_all};
use crate::watched_stub_kcode::{kvm, kptr, KCfg, ktag, kvar, kvar_at, kcorr, mch, KOut, krun,
    kcfgs, kcfg0, lemma_kinit_corr, lemma_kcfgs, lemma_krun_corr, kst_ok, kst_oks, noexp, kargs_known,
    mchs, kchs, lemma_mchs_kchs, lemma_kvar_ptr, lemma_krun_append, lemma_kst_oks_add,
    lemma_kst_oks_stub};

verus! {

// =============================================================================================
// Part 1. The keep on the `k`-slot monitor
// =============================================================================================

/// A keep as the code makes it at the tracked byte (`fp_keep_node`'s results): the kept
/// variable, the argument it is kept from, the declared permission's code
/// (`WATCHED_FP_PERM_*`), and the new borrow's kind (whether its pointee covers the byte, the
/// byte is in an `UnsafeCell` of it, the type is `Freeze`, the borrow is shared).
pub struct KcItem {
    pub kv: nat,
    pub src: nat,
    pub perm: u8,
    pub covers: bool,
    pub in_cell: bool,
    pub freeze: bool,
    pub is_shared: bool,
}

/// The keep is a `Cell` at the byte (`watched_is_cell`): it creates no tag and acts through its
/// source.
pub open spec fn kc_cell(it: KcItem) -> bool {
    it.is_shared && (if it.covers { it.in_cell } else { !it.freeze })
}

/// The node `watched_lower` makes from the permission code `perm` (Reserved for any code but
/// those of Reserved with interior mutability, Active, Frozen and Disabled).
pub open spec fn decl_node(perm: u8) -> WNode {
    WNode {
        perm: if perm == 4 {
            Perm::Disabled
        } else if perm == 3 {
            Perm::Frozen
        } else if perm == 2 {
            Perm::Active
        } else {
            Perm::Reserved { conflicted: false, interior: perm == 1 }
        },
        protected: false,
        strong: false,
        initialized: true,
        cell: false,
    }
}

/// The model's keep for the code's.
pub open spec fn kc_model(it: KcItem) -> KItem {
    KItem { kv: it.kv, src: it.src, node: decl_node(it.perm), cell: kc_cell(it) }
}

/// The choice of the pick (`any_raw`): `W` for 0, none otherwise.
pub open spec fn kchoice(pick: u8) -> u8 {
    if pick == 0 { 0u8 } else { 255u8 }
}

/// `watched_lower` on the view: `W`'s permission fields set to the declared node.
pub open spec fn klower(s: KState, perm: u8) -> KState {
    KState {
        w: WatchedSlot {
            valid: perm != 4,
            active: perm == 2,
            frozen: perm == 3,
            conflicted: false,
            interior: perm == 1,
            protected: false,
            strong: false,
            initialized: true,
            ..s.w
        },
        ..s
    }
}

/// `W`'s own tag (the test `fp_keep_new` makes on the new tag).
pub open spec fn kown_w(r: u8) -> bool {
    r & 0xC0u8 == 0x40u8 && r & 1u8 != 0u8
}

/// The source's tag is unknown, created from an integer or of a wildcard tree.
pub open spec fn kkeep_unknown(s: KState, p: u8) -> bool {
    p == WATCHED_UNKNOWN_TAG || p == WATCHED_EXPOSED_TAG || (p <= 0xE0u8 && s.tree_count != 0
        && ktree_of(s, p) != 0)
}

pub open spec fn kkeep_tag(s: KState, p: u8, it: KcItem, pick: u8) -> u8 {
    if kkeep_unknown(s, p) {
        WATCHED_UNKNOWN_TAG
    } else if p == WATCHED_OTHER_TAG {
        WATCHED_OTHER_TAG
    } else {
        knb_tag(s, p, true, it.covers, it.in_cell, it.freeze, it.is_shared, false, kchoice(pick), false)
    }
}

pub open spec fn kkeep_state(s: KState, p: u8, it: KcItem, pick: u8) -> KState {
    if kkeep_unknown(s, p) || p == WATCHED_OTHER_TAG {
        s
    } else {
        let s1 = knb_state(s, p, true, it.covers, it.in_cell, it.freeze, it.is_shared, false, false,
            kchoice(pick), false);
        if kown_w(knb_tag(s, p, true, it.covers, it.in_cell, it.freeze, it.is_shared, false,
            kchoice(pick), false)) {
            klower(s1, it.perm)
        } else {
            s1
        }
    }
}

/// The code's keep: the kept variable gets the new tag.
pub open spec fn kkeep(c: KCfg, k: Call, it: KcItem, pick: u8) -> KCfg {
    let p = ktag(c, k.av[it.src as int]);
    KCfg { s: kkeep_state(c.s, p, it, pick), tags: c.tags.insert(it.kv, kkeep_tag(c.s, p, it, pick)),
        stubbed: c.stubbed }
}

// ---------------------------------------------------------------------------------------------
// Bits
// ---------------------------------------------------------------------------------------------

pub proof fn lemma_own_bits(below: u8)
    requires below < 64u8,
    ensures
        kown_w((0x40u8 | below | 1u8) as u8),
        (0x40u8 | below | 1u8) as u8 & 63u8 == (below | 1u8) as u8,
        (0x40u8 | below | 1u8) as u8 >= 0x40u8 && ((0x40u8 | below | 1u8) as u8) < 0x80u8,
        !kown_w(below),
        !kown_w(0xC0u8),
        (below | 1u8) as u8 & 2u8 == below & 2u8,
        (below | 1u8) as u8 & 1u8 != 0u8,
{
    assert(kown_w((0x40u8 | below | 1u8) as u8)) by (bit_vector)
        requires below < 64u8;
    assert((0x40u8 | below | 1u8) as u8 & 63u8 == (below | 1u8) as u8) by (bit_vector)
        requires below < 64u8;
    assert((0x40u8 | below | 1u8) as u8 >= 0x40u8 && ((0x40u8 | below | 1u8) as u8) < 0x80u8) by (
        bit_vector)
        requires below < 64u8;
    assert(!kown_w(below)) by (bit_vector)
        requires below < 64u8;
    assert(!kown_w(0xC0u8)) by (bit_vector);
    assert((below | 1u8) as u8 & 2u8 == below & 2u8) by (bit_vector);
    assert((below | 1u8) as u8 & 1u8 != 0u8) by (bit_vector);
}

pub proof fn lemma_cell_tag_bits(p: u8)
    requires p <= 0xCDu8,
    ensures
        !kown_w(kcell_tag(p)),
        kcell_tag(p) & 63u8 == p & 63u8,
        kcell_tag(p) <= 0xCDu8,
        (kcell_tag(p) < 0xC0u8) == (p < 0xC0u8),
        !(0x40u8 <= kcell_tag(p) && kcell_tag(p) < 0x80u8),
{
    if p >= 0x40u8 && p < 0x80u8 {
        assert(kcell_tag(p) == (p + 0x40u8) as u8);
        assert(!kown_w((p + 0x40u8) as u8)) by (bit_vector)
            requires p >= 0x40u8 && p < 0x80u8;
        assert(((p + 0x40u8) as u8) & 63u8 == p & 63u8) by (bit_vector)
            requires p >= 0x40u8 && p < 0x80u8;
    } else if p == 0u8 {
        // A `Cell` of the root has its own mark, below no slot.
        assert(kcell_tag(p) == 0x80u8);
        assert(!kown_w(0x80u8)) by (bit_vector);
        assert(0x80u8 & 63u8 == 0u8 & 63u8) by (bit_vector);
    } else {
        assert(kcell_tag(p) == p);
        assert(!kown_w(p)) by (bit_vector)
            requires !(p >= 0x40u8 && p < 0x80u8);
    }
}

pub proof fn lemma_bit0_clear(x: u8, c: u8)
    requires x & !c == 0u8, c & 1u8 == 0u8,
    ensures x & 1u8 == 0u8,
{
    assert(x & 1u8 == 0u8) by (bit_vector)
        requires x & !c == 0u8, c & 1u8 == 0u8;
}

pub proof fn lemma_chosen_or(c: u8, below: u8)
    requires below & !c == 0u8,
    ensures (below | 1u8) as u8 & !((c | 1u8) as u8) == 0u8, below & !((c | 1u8) as u8) == 0u8,
{
    assert((below | 1u8) as u8 & !((c | 1u8) as u8) == 0u8) by (bit_vector)
        requires below & !c == 0u8;
    assert(below & !((c | 1u8) as u8) == 0u8) by (bit_vector)
        requires below & !c == 0u8;
}

// ---------------------------------------------------------------------------------------------
// The keep from a known source
// ---------------------------------------------------------------------------------------------

/// The plan of the keep's new borrow from a known source, under the invariants.
pub proof fn lemma_kkeep_plan(s0: KState, p: u8, it: KcItem, pick: u8)
    requires ksinv(s0), ktag_inv(s0, p),
    ensures ({
        let pl = knb_plan(s0, p, true, it.covers, it.in_cell, it.freeze, it.is_shared, false,
            kchoice(pick), false);
        &&& !pl.other && !pl.unknown && !pl.wild && !pl.tree_full && !pl.grow && !pl.new_tree
        &&& pl.is_cell == kc_cell(it)
        &&& pl.fresh
        &&& pl.fresh_ref == !kc_cell(it)
        &&& pl.below == kbelow(p)
        &&& pl.tree == 0u8
        &&& pl.pick_w == (!kc_cell(it) && pick == 0 && !s0.w.chosen)
        &&& !pl.pick_t && !pl.pick_e1 && !pl.pick_e2 && !pl.pick_e3 && !pl.pick_e4
        &&& pl.picked == (if pl.pick_w { 1u8 } else { 0u8 })
        &&& pl.anc == (pl.below | pl.picked) as u8
        &&& !kkeep_unknown(s0, p) && p != WATCHED_OTHER_TAG
        &&& kbelow(p) < 64u8
    }),
{
    reveal(ksinv);
    let pl = knb_plan(s0, p, true, it.covers, it.in_cell, it.freeze, it.is_shared, false,
        kchoice(pick), false);
    assert(p <= 0xCDu8);
    assert(kbelow(p) < 64u8) by (bit_vector)
        requires kbelow(p) == (if p < 0xC0u8 { p & 63u8 } else { 0u8 });
    assert(pl.picked == m6(pl.pick_w, false, false, false, false, false));
    assert((1u8 | 0u8 | 0u8 | 0u8 | 0u8 | 0u8) == 1u8) by (bit_vector);
    assert((0u8 | 0u8 | 0u8 | 0u8 | 0u8 | 0u8) == 0u8) by (bit_vector);
}

/// A slot that the new borrow does not fill is as it was.
pub proof fn lemma_fill_none(x: WatchedSlot, anc: u8, tree: u8, covers: bool, interior: bool,
    is_shared: bool, is_protected: bool, is_strong: bool, a: bool)
    ensures crate::watched_impl::fill_fn(x, false, anc, tree, covers, interior, is_shared,
        is_protected, is_strong, a) == x,
{
    reveal(crate::watched_impl::fill_fn);
}

/// What the keep gives from a known source, on the view.
pub open spec fn kkeep_ok(s0: KState, p: u8, it: KcItem, pick: u8) -> bool {
    let s2 = kkeep_state(s0, p, it, pick);
    let r = kkeep_tag(s0, p, it, pick);
    let bw = kbelow(p) & 1u8 != 0u8;
    let bt = kbelow(p) & 2u8 != 0u8;
    let fills = !kc_cell(it) && pick == 0 && !s0.w.chosen;
    &&& ksinv(s2)
    &&& ktag_inv(s2, r)
    &&& kvm(s2) == (if fills { SMon { w: Some(decl_node(it.perm)), tw: bt, wt: false, ..kvm(s0) } }
        else { kvm(s0) })
    &&& plain(kptr(s2, r)) == (SPtr::Tag { w: fills || bw, t: bt, own: Own::No })
    &&& forall|t2: u8| #[trigger] ktag_inv(s0, t2) ==> ktag_inv(s2, t2) && kptr(s2, t2) == kptr(s0, t2)
}

/// The new borrow from a known source fills nothing (a `Cell`, or no pick of a free `W`): the
/// state is as it was.
#[verifier::spinoff_prover]
pub proof fn lemma_kkeep_nofill_state(s0: KState, p: u8, it: KcItem, pick: u8)
    requires ksinv(s0), ktag_inv(s0, p), !(!kc_cell(it) && pick == 0 && !s0.w.chosen),
    ensures knb_state(s0, p, true, it.covers, it.in_cell, it.freeze, it.is_shared, false, false,
        kchoice(pick), false) == s0,
{
    lemma_kkeep_plan(s0, p, it, pick);
    let pl = knb_plan(s0, p, true, it.covers, it.in_cell, it.freeze, it.is_shared, false,
        kchoice(pick), false);
    let a = s0.any_write;
    // The fill's arguments as `knb_state` passes them (a `Cell` is no reference's slot).
    let cv = it.covers && !pl.is_cell;
    let sh = it.is_shared && !pl.is_cell;
    lemma_fill_none(s0.w, pl.anc, pl.tree, cv, pl.interior, sh, false, false, a);
    lemma_fill_none(s0.t, pl.anc, pl.tree, cv, pl.interior, sh, false, false, a);
    lemma_fill_none(s0.e1, pl.anc, pl.tree, cv, pl.interior, sh, false, false, a);
    lemma_fill_none(s0.e2, pl.anc, pl.tree, cv, pl.interior, sh, false, false, a);
    lemma_fill_none(s0.e3, pl.anc, pl.tree, cv, pl.interior, sh, false, false, a);
    lemma_fill_none(s0.e4, pl.anc, pl.tree, cv, pl.interior, sh, false, false, a);
    crate::watched_stub_kcode::lemma_nb_cell_none(s0.cell, s0.cexposed, if pl.is_cell { 0xFFu8 }
        else { 0u8 });
    assert(knew_tree(s0, false) == s0);
}

/// A `Cell` keep: the source's tag, as a `Cell` mark where it is a slot's own tag.
#[verifier::spinoff_prover]
pub proof fn lemma_kkeep_cell(s0: KState, p: u8, it: KcItem, pick: u8)
    requires ksinv(s0), ktag_inv(s0, p), kc_cell(it),
    ensures kkeep_ok(s0, p, it, pick),
{
    lemma_kkeep_plan(s0, p, it, pick);
    lemma_kkeep_nofill_state(s0, p, it, pick);
    lemma_cell_tag_bits(p);
    let r = kcell_tag(p);
    assert(kkeep_tag(s0, p, it, pick) == r);
    assert(kkeep_state(s0, p, it, pick) == s0);
    assert(kbelow(r) == kbelow(p));
    assert(ktag_inv(s0, r));
}

/// A new borrow of a known source that fills no slot: a plain tag below the source's slots.
#[verifier::spinoff_prover]
pub proof fn lemma_kkeep_nopick(s0: KState, p: u8, it: KcItem, pick: u8)
    requires ksinv(s0), ktag_inv(s0, p), !kc_cell(it), !(pick == 0 && !s0.w.chosen),
    ensures kkeep_ok(s0, p, it, pick),
{
    lemma_kkeep_plan(s0, p, it, pick);
    lemma_kkeep_nofill_state(s0, p, it, pick);
    let below = kbelow(p);
    lemma_own_bits(below);
    let r = kkeep_tag(s0, p, it, pick);
    assert(r == (if below != 0u8 { below } else { 0xC0u8 }));
    assert(kkeep_state(s0, p, it, pick) == s0);
    assert(below & 63u8 == below) by (bit_vector)
        requires below < 64u8;
    assert(kbelow(r) == below);
    assert(ktag_inv(s0, r));
}

/// `W` after the keep's fill and lowering.
pub open spec fn kfill_slot(anc: u8, perm: u8, a: bool) -> WatchedSlot {
    WatchedSlot {
        chosen: true,
        anc,
        tree: 0u8,
        valid: perm != 4,
        active: perm == 2,
        frozen: perm == 3,
        conflicted: false,
        interior: perm == 1,
        protected: false,
        strong: false,
        initialized: true,
        exposed: false,
        maybe_disabled: false,
        since_write: true,
        after_write: a,
    }
}

pub open spec fn kfill_state(s0: KState, below: u8, perm: u8) -> KState {
    KState { w: kfill_slot((below | 1u8) as u8, perm, s0.any_write), ..s0 }
}

/// The fill keeps the `Cell` slots and the exposed `Cell`s: `W` is neither.
#[verifier::spinoff_prover]
pub proof fn lemma_kkeep_fill_cells(s0: KState, p: u8, it: KcItem, pick: u8)
    requires ksinv(s0), ktag_inv(s0, p), !kc_cell(it), pick == 0, !s0.w.chosen,
    ensures ({
        let s1 = knb_state(s0, p, true, it.covers, it.in_cell, it.freeze, it.is_shared, false, false,
            kchoice(pick), false);
        s1.cell == s0.cell && s1.cexposed == s0.cexposed
    }),
{
    lemma_kkeep_plan(s0, p, it, pick);
    crate::watched_stub_kcode::lemma_ksinv_cells(s0);
    lemma_m6_bit6(s0.w.chosen, s0.t.chosen, s0.e1.chosen, s0.e2.chosen, s0.e3.chosen, s0.e4.chosen);
    assert(kchosen(s0) & 1u8 == 0u8);
    crate::watched_stub_kcode::lemma_nb_cell_w(s0.cell, s0.cexposed, kchosen(s0));
}

/// The fill's state and tag.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kkeep_fill_shape(s0: KState, p: u8, it: KcItem, pick: u8)
    requires ksinv(s0), ktag_inv(s0, p), !kc_cell(it), pick == 0, !s0.w.chosen,
    ensures
        kkeep_state(s0, p, it, pick) == kfill_state(s0, kbelow(p), it.perm),
        kkeep_tag(s0, p, it, pick) == (0x40u8 | kbelow(p) | 1u8) as u8,
{
    lemma_kkeep_plan(s0, p, it, pick);
    let pl = knb_plan(s0, p, true, it.covers, it.in_cell, it.freeze, it.is_shared, false,
        kchoice(pick), false);
    let below = kbelow(p);
    lemma_own_bits(below);
    reveal(crate::watched_impl::fill_fn);
    assert(pl.anc == (below | 1u8) as u8);
    assert((0x40u8 | ((below | 1u8) as u8)) as u8 == (0x40u8 | below | 1u8) as u8) by (bit_vector);
    let a = s0.any_write;
    lemma_fill_none(s0.t, pl.anc, pl.tree, it.covers, pl.interior, it.is_shared, false, false, a);
    lemma_fill_none(s0.e1, pl.anc, pl.tree, it.covers, pl.interior, it.is_shared, false, false, a);
    lemma_fill_none(s0.e2, pl.anc, pl.tree, it.covers, pl.interior, it.is_shared, false, false, a);
    lemma_fill_none(s0.e3, pl.anc, pl.tree, it.covers, pl.interior, it.is_shared, false, false, a);
    lemma_fill_none(s0.e4, pl.anc, pl.tree, it.covers, pl.interior, it.is_shared, false, false, a);
    assert(knew_tree(s0, false) == s0);
    let s1 = knb_state(s0, p, true, it.covers, it.in_cell, it.freeze, it.is_shared, false, false,
        kchoice(pick), false);
    assert(s1.w == crate::watched_impl::fill_fn(s0.w, true, pl.anc, pl.tree, it.covers, pl.interior,
        it.is_shared, false, false, a));
    assert(klower(s1, it.perm).w == kfill_slot((below | 1u8) as u8, it.perm, a));
    lemma_kkeep_fill_cells(s0, p, it, pick);
    assert(klower(s1, it.perm) == kfill_state(s0, below, it.perm));
}

/// The fill keeps the invariants; the chosen slots gain `W`.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn lemma_kkeep_fill_inv(s0: KState, below: u8, perm: u8)
    requires ksinv(s0), !s0.w.chosen, below < 64u8, below & !kchosen(s0) == 0u8,
    ensures
        ksinv(kfill_state(s0, below, perm)),
        kchosen(kfill_state(s0, below, perm)) == (kchosen(s0) | 1u8) as u8,
        kchosen(s0) & 1u8 == 0u8,
{
    reveal(ksinv);
    let s2 = kfill_state(s0, below, perm);
    let w2 = s2.w;
    let c0 = kchosen(s0);
    // The exposed `Cell`s stay on chosen slots.
    lemma_chosen_or(c0, s0.cexposed);
    lemma_m6_bit6(s0.w.chosen, s0.t.chosen, s0.e1.chosen, s0.e2.chosen, s0.e3.chosen, s0.e4.chosen);
    lemma_own_bits(below);
    lemma_m6_or(false, s0.t.chosen, s0.e1.chosen, s0.e2.chosen, s0.e3.chosen, s0.e4.chosen, true,
        false, false, false, false, false);
    assert((1u8 | 0u8 | 0u8 | 0u8 | 0u8 | 0u8) == 1u8) by (bit_vector);
    let c2 = kchosen(s2);
    assert(c2 == (c0 | 1u8) as u8);
    lemma_m6_bit6(true, s0.t.chosen, s0.e1.chosen, s0.e2.chosen, s0.e3.chosen, s0.e4.chosen);
    lemma_chosen_or(c0, below);
    if s0.t.chosen {
        lemma_chosen_or(c0, s0.t.anc);
        lemma_bit0_clear(s0.t.anc, c0);
    }
    if s0.e1.chosen {
        lemma_chosen_or(c0, s0.e1.anc);
        lemma_bit0_clear(s0.e1.anc, c0);
    }
    if s0.e2.chosen {
        lemma_chosen_or(c0, s0.e2.anc);
        lemma_bit0_clear(s0.e2.anc, c0);
    }
    if s0.e3.chosen {
        lemma_chosen_or(c0, s0.e3.anc);
        lemma_bit0_clear(s0.e3.anc, c0);
    }
    if s0.e4.chosen {
        lemma_chosen_or(c0, s0.e4.anc);
        lemma_bit0_clear(s0.e4.anc, c0);
    }
    assert(below & 2u8 != 0u8 ==> c0 & 2u8 != 0u8) by (bit_vector)
        requires below & !c0 == 0u8;
    assert(slot_ok(w2));
    assert(slot_inv(w2, 1u8));
    assert(kanc_ok(w2, 1u8, c2));
    assert(kanc_ok(s2.t, 2u8, c2));
    assert(kanc_ok(s2.e1, 4u8, c2));
    assert(kanc_ok(s2.e2, 8u8, c2));
    assert(kanc_ok(s2.e3, 16u8, c2));
    assert(kanc_ok(s2.e4, 32u8, c2));
    assert(kdist(w2, s2.t) && kdist(w2, s2.e1) && kdist(w2, s2.e2) && kdist(w2, s2.e3) && kdist(w2,
        s2.e4));
}

/// The new borrow fills `W`, which the lowering sets to the declared node.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn lemma_kkeep_fill(s0: KState, p: u8, it: KcItem, pick: u8)
    requires ksinv(s0), ktag_inv(s0, p), !kc_cell(it), pick == 0, !s0.w.chosen,
    ensures kkeep_ok(s0, p, it, pick),
{
    lemma_kkeep_plan(s0, p, it, pick);
    lemma_kkeep_fill_shape(s0, p, it, pick);
    let below = kbelow(p);
    lemma_own_bits(below);
    assert(ktag_inv(s0, p));
    lemma_kkeep_fill_inv(s0, below, it.perm);
    let s2 = kfill_state(s0, below, it.perm);
    let c0 = kchosen(s0);
    let c2 = kchosen(s2);
    let r = (0x40u8 | below | 1u8) as u8;
    lemma_chosen_or(c0, below);
    // The new tag.
    lemma_kslot_of_has(s2, (below | 1u8) as u8);
    assert(kbelow(r) == (below | 1u8) as u8);
    assert(ktag_inv(s2, r));
    assert(kis_w(s2, r));
    // The view.
    assert(slot_node(s2.w) == decl_node(it.perm));
    assert(below & 2u8 != 0u8 ==> c0 & 2u8 != 0u8) by (bit_vector)
        requires below & !c0 == 0u8;
    lemma_m6_bit6(s0.w.chosen, s0.t.chosen, s0.e1.chosen, s0.e2.chosen, s0.e3.chosen, s0.e4.chosen);
    reveal(ksinv);
    if s0.t.chosen {
        lemma_chosen_or(c0, s0.t.anc);
        lemma_bit0_clear(s0.t.anc, c0);
    }
    assert(kvm(s2).w == Some(decl_node(it.perm)));
    assert(kvm(s2).t == kvm(s0).t);
    assert(kvm(s2).tw == (below & 2u8 != 0u8));
    assert(!kvm(s2).wt);
    assert(!kvm(s0).tw && !kvm(s0).wt);
    // Every other tag keeps its view.
    assert forall|t2: u8| #[trigger] ktag_inv(s0, t2) implies ktag_inv(s2, t2) && kptr(s2, t2)
        == kptr(s0, t2) by {
        let b2 = kbelow(t2);
        lemma_chosen_or(c0, b2);
        assert(b2 & 1u8 == 0u8) by (bit_vector)
            requires b2 & !c0 == 0u8, c0 & 1u8 == 0u8;
        assert(b2 != (below | 1u8) as u8);
        if 0x40u8 <= t2 && t2 < 0xC0u8 {
            lemma_kslot_of_has(s0, b2);
            lemma_kslot_of_has(s2, b2);
        }
        assert(!kis_w(s2, t2) && !kis_w(s0, t2));
        assert(kis_t(s2, t2) == kis_t(s0, t2));
    }
}

/// **The code's keep from a known source, on the view.**
pub proof fn lemma_kkeep_known(s0: KState, p: u8, it: KcItem, pick: u8)
    requires ksinv(s0), ktag_inv(s0, p),
    ensures kkeep_ok(s0, p, it, pick),
{
    if kc_cell(it) {
        lemma_kkeep_cell(s0, p, it, pick);
    } else if pick == 0 && !s0.w.chosen {
        lemma_kkeep_fill(s0, p, it, pick);
    } else {
        lemma_kkeep_nopick(s0, p, it, pick);
    }
}

// =============================================================================================
// Part 2. The code's keep is the model's
// =============================================================================================

/// The model's choice for the code's pick.
pub open spec fn pick_ch(pick: u8) -> Ch {
    if pick == 0 { Ch::W } else { Ch::No }
}

/// **One keep.** From related configurations, the code's keep and the model's (`kst`: `Keep`
/// with the declared node, or for a `Cell` the source's tag) give related configurations. The
/// kept pointer is no protector variable, so its own-reference flag does not matter.
#[verifier::spinoff_prover]
pub proof fn lemma_kkeep_corr(kc: KCfg, c: Cfg, pv: ISet<nat>, k: Call, it: KcItem, pick: u8, ch: Ch)
    requires
        kcorr(kc, c, pv),
        !pv.contains(it.kv),
        it.src < k.av.len(),
        (ch is W) == (pick == 0),
    ensures ({
        let o = sstep(c, kst(k, kc_model(it)), ch);
        &&& o is Ok
        &&& kcorr(kkeep(kc, k, it, pick), o->Ok_0, pv)
    }),
{
    let mi = kc_model(it);
    let sv = k.av[it.src as int];
    let p = ktag(kc, sv);
    let o = sstep(c, kst(k, mi), ch);
    let kc2 = kkeep(kc, k, it, pick);
    assert(kvar_at(kc, c, pv, sv));
    assert(decl_ok(decl_node(it.perm)));
    if !mi.cell {
        assert(o == skeep(c, it.kv, sv, decl_node(it.perm), ch));
    }
    if p <= 0xE0u8 {
        assert(ktag_inv(kc.s, p));
        lemma_kkeep_known(kc.s, p, it, pick);
        assert(get(c.env, sv) == kptr(kc.s, p) || get(c.env, sv) == plain(kptr(kc.s, p)));
    } else {
        assert(p == WATCHED_UNKNOWN_TAG);
        assert(kkeep_state(kc.s, p, it, pick) == kc.s);
        assert(get(c.env, sv) == SPtr::Unknown);
    }
    let c2 = o->Ok_0;
    assert(o is Ok);
    assert(kvm(kc2.s) == c2.m);
    assert(ksinv(kc2.s));
    assert forall|v: nat| #[trigger] kvar_at(kc2, c2, pv, v) by {
        if v == it.kv {
            assert(ktag(kc2, v) == kkeep_tag(kc.s, p, it, pick));
            assert(c2.env.dom().contains(v));
        } else {
            assert(ktag(kc2, v) == ktag(kc, v));
            assert(get(c2.env, v) == get(c.env, v)) by {
                if c.env.dom().contains(v) {
                    assert(c2.env[v] == c.env[v]);
                }
            }
            assert(kvar_at(kc, c, pv, v));
        }
    }
}

/// The code's keeps, in order, with their picks.
pub open spec fn kkeeps(c: KCfg, k: Call, ks: Seq<KcItem>, picks: Seq<u8>) -> KCfg
    decreases ks.len(),
{
    if ks.len() == 0 {
        c
    } else {
        kkeeps(kkeep(c, k, ks[0], picks[0]), k, ks.drop_first(), picks.drop_first())
    }
}

pub open spec fn kc_models(ks: Seq<KcItem>) -> Seq<KItem> {
    Seq::new(ks.len(), |j: int| kc_model(ks[j]))
}

pub open spec fn pick_chs(picks: Seq<u8>) -> Seq<Ch> {
    Seq::new(picks.len(), |j: int| pick_ch(picks[j]))
}

/// The code's choice for the model's.
pub open spec fn ch_pick(ch: Ch) -> u8 {
    if ch is W { 0u8 } else { 1u8 }
}

pub open spec fn ch_picks(chs: Seq<Ch>) -> Seq<u8> {
    Seq::new(chs.len(), |j: int| ch_pick(chs[j]))
}

/// The kept variables are no protector variables, and the sources are arguments.
pub open spec fn kcs_ok(k: Call, ks: Seq<KcItem>, pv: ISet<nat>) -> bool {
    forall|j: int| 0 <= j < ks.len() ==> !pv.contains((#[trigger] ks[j]).kv) && ks[j].src < k.av.len()
}

/// **The keeps.** From related configurations, the code's keeps and the model's (with the
/// choices of the picks) give related configurations; the model's keeps pass.
pub proof fn lemma_kkeeps_corr(kc: KCfg, c: Cfg, pv: ISet<nat>, k: Call, ks: Seq<KcItem>,
    picks: Seq<u8>)
    requires kcorr(kc, c, pv), picks.len() == ks.len(), kcs_ok(k, ks, pv),
    ensures
        run(c, seg_k(k, kc_models(ks)), pick_chs(picks)) is Ok,
        kcorr(kkeeps(kc, k, ks, picks), run(c, seg_k(k, kc_models(ks)), pick_chs(picks))->Ok_0, pv),
        kkeeps(kc, k, ks, picks).stubbed == kc.stubbed,
    decreases ks.len(),
{
    if ks.len() > 0 {
        let it = ks[0];
        let ms = kc_models(ks);
        let chs = pick_chs(picks);
        assert(seg_k(k, ms)[0] == kst(k, kc_model(it)));
        assert(seg_k(k, ms).drop_first() =~= seg_k(k, kc_models(ks.drop_first())));
        assert(chs[0] == pick_ch(picks[0]));
        assert(chs.drop_first() =~= pick_chs(picks.drop_first()));
        assert(!pv.contains(ks[0].kv) && ks[0].src < k.av.len());
        lemma_kkeep_corr(kc, c, pv, k, it, picks[0], pick_ch(picks[0]));
        let c2 = sstep(c, kst(k, kc_model(it)), pick_ch(picks[0]))->Ok_0;
        assert(kcs_ok(k, ks.drop_first(), pv)) by {
            assert forall|j: int| 0 <= j < ks.drop_first().len() implies !pv.contains((
                #[trigger] ks.drop_first()[j]).kv) && ks.drop_first()[j].src < k.av.len() by {
                assert(ks.drop_first()[j] == ks[j + 1]);
            }
        }
        lemma_kkeeps_corr(kkeep(kc, k, it, picks[0]), c2, pv, k, ks.drop_first(), picks.drop_first());
    }
}

/// The model's keeps read of their choices only whether each is `W`.
pub proof fn lemma_seg_k_choices(c: Cfg, k: Call, ks: Seq<KItem>, ch1: Seq<Ch>, ch2: Seq<Ch>)
    requires
        ch1.len() == ks.len(),
        ch2.len() == ks.len(),
        forall|j: int| 0 <= j < ks.len() ==> (#[trigger] ch1[j] is W) == (ch2[j] is W),
    ensures run(c, seg_k(k, ks), ch1) == run(c, seg_k(k, ks), ch2),
    decreases ks.len(),
{
    if ks.len() > 0 {
        let st = kst(k, ks[0]);
        assert(seg_k(k, ks)[0] == st);
        assert(seg_k(k, ks).drop_first() =~= seg_k(k, ks.drop_first()));
        assert(ch1[0] is W == ch2[0] is W);
        assert(sstep(c, st, ch1[0]) == sstep(c, st, ch2[0]));
        if let SOut::Ok(c2) = sstep(c, st, ch1[0]) {
            assert forall|j: int| 0 <= j < ks.drop_first().len() implies (
                #[trigger] ch1.drop_first()[j] is W) == (ch2.drop_first()[j] is W) by {
                assert(ch1.drop_first()[j] == ch1[j + 1]);
                assert(ch2.drop_first()[j] == ch2[j + 1]);
            }
            lemma_seg_k_choices(c2, k, ks.drop_first(), ch1.drop_first(), ch2.drop_first());
        }
    }
}

// =============================================================================================
// Part 3. Stub soundness with keeps, for the code
// =============================================================================================

/// The stub's segments before its keeps, and after them.
pub open spec fn eaf_seg(k: Call) -> Seq<Stmt> {
    seg_e(k) + seg_a(k) + seg_f(k)
}

pub open spec fn rest_seg(k: Call, ks: Seq<KcItem>, cont: Seq<Stmt>) -> Seq<Stmt> {
    seg_r(kc_models(ks)) + seg_p(k) + cont
}

/// The program with the stub and its keeps as Kani runs it: the caller's prefix; the stub's gate
/// (`kargs_known`); the stub's entry, footprint replay and value havoc; its keeps (`fp_keep_new`,
/// with the picks); the return of the kept pointers, the protector ends and the rest of the caller.
pub open spec fn krun_stub_k(kc0: KCfg, k: Call, ks: Seq<KcItem>, pre: Seq<Stmt>, cont: Seq<Stmt>,
    chs: Seq<u8>, picks: Seq<u8>) -> KOut {
    let n = pre.len() as int;
    let ne = eaf_seg(k).len() as int;
    match krun(kc0, pre, chs.subrange(0, n)) {
        KOut::Ok(kc) => if !kargs_known(k, kc) {
            KOut::Fail
        } else {
            match krun(KCfg { stubbed: true, ..kc }, eaf_seg(k), chs.subrange(n, n + ne)) {
                KOut::Ok(kc1) => krun(kkeeps(kc1, k, ks, picks), rest_seg(k, ks, cont), chs.subrange(n
                    + ne, chs.len() as int)),
                o => o,
            }
        },
        o => o,
    }
}

pub proof fn lemma_kst_oks_r(ks: Seq<KcItem>, k: Call, pv: ISet<nat>)
    requires kcs_ok(k, ks, pv),
    ensures kst_oks(seg_r(kc_models(ks)), pv),
{
    let r = seg_r(kc_models(ks));
    assert forall|i: int| 0 <= i < r.len() implies kst_ok(#[trigger] r[i], pv) by {
        assert(r[i] == Stmt::Pass { dst: ks[i].kv, src: ks[i].kv });
        assert(!pv.contains(ks[i].kv));
    }
}

/// The fragment's conditions of the programs' parts.
pub proof fn lemma_kst_oks_progs_k(k: Call, body: Seq<Stmt>, ks: Seq<KcItem>, pv: ISet<nat>,
    pre: Seq<Stmt>, cont: Seq<Stmt>)
    requires
        kcs_ok(k, ks, pv),
        kst_oks(pre, pv),
        kst_oks(seg_e(k), pv),
        kst_oks(body, pv),
        kst_oks(seg_p(k), pv),
        kst_oks(cont, pv),
    ensures
        kst_oks(pre + (call_body_k(k, body, kc_models(ks)) + cont), pv),
        kst_oks(eaf_seg(k), pv),
        kst_oks(rest_seg(k, ks, cont), pv),
{
    let r = seg_r(kc_models(ks));
    lemma_kst_oks_r(ks, k, pv);
    lemma_kst_oks_add(seg_e(k), body, pv);
    lemma_kst_oks_add(seg_e(k) + body, r, pv);
    lemma_kst_oks_add(seg_e(k) + body + r, seg_p(k), pv);
    lemma_kst_oks_add(call_body_k(k, body, kc_models(ks)), cont, pv);
    lemma_kst_oks_add(pre, call_body_k(k, body, kc_models(ks)) + cont, pv);
    lemma_kst_oks_stub(k, pv);
    lemma_kst_oks_add(seg_e(k), seg_a(k), pv);
    lemma_kst_oks_add(seg_e(k) + seg_a(k), seg_f(k), pv);
    lemma_kst_oks_add(r, seg_p(k), pv);
    lemma_kst_oks_add(r + seg_p(k), cont, pv);
}

/// Where every run of the code's prefix that reaches the call has the arguments' tags known (the
/// gate passes), so does every run of the model's: `theorem_stub_sound_k`'s hypothesis at the
/// call (`call_ok_all`).
pub proof fn lemma_kcall_ok_all(k: Call, fresh: bool, ev: ISet<nat>, pre: Seq<Stmt>, s0: KState,
    obj: usize, off: usize, ne: u8, st0: bool)
    requires
        kst_oks(pre, ev),
        st0 || noexp(pre),
        fresh ==> forall|i: int| 0 <= i < pre.len() ==> !(#[trigger] pre[i] is Retag),
        kinit(s0, obj, off, ne),
        forall|chp: Seq<u8>| chp.len() == pre.len() && #[trigger] krun(kcfgs(s0, st0), pre, chp) is Ok
            ==> kargs_known(k, krun(kcfgs(s0, st0), pre, chp)->Ok_0),
    ensures call_ok_all(k, fresh, pre),
{
    let kc0 = kcfgs(s0, st0);
    let c0 = init_cfg();
    lemma_kinit_corr(s0, obj, off, ne, ev);
    lemma_kcfgs(s0, st0);
    assert forall|chp: Seq<Ch>| chp.len() == pre.len() && #[trigger] run(init_cfg(), pre, chp) is Ok
        implies ({
        let c = run(init_cfg(), pre, chp)->Ok_0;
        args_known(k, c) && (fresh ==> (c.m.w is None && c.m.t is None))
    }) by {
        lemma_mchs_kchs(chp);
        let kp = kchs(chp);
        lemma_krun_corr(kc0, c0, ev, pre, kp);
        let c = run(c0, pre, chp)->Ok_0;
        let kc = krun(kc0, pre, kp)->Ok_0;
        assert(kargs_known(k, kc));
        assert forall|i: int| 0 <= i < k.cv.len() implies (#[trigger] k.entry[i] is Out || get(
            c.env, k.cv[i]) is Tag) by {
            assert(kvar_at(kc, c, ev, k.cv[i]));
            if !(k.entry[i] is Out) {
                lemma_kvar_ptr(kc.s, ktag(kc, k.cv[i]), get(c.env, k.cv[i]), ev.contains(k.cv[i]));
            }
        }
        if fresh {
            assert forall|i: int| 0 <= i < pre.len() implies !(#[trigger] pre[i] is Retag) && !(
                pre[i] is Keep) by {
                assert(kst_ok(pre[i], ev));
            }
            crate::watched_stub_kcode::lemma_run_noretag(c0, pre, chp);
        }
    }
}

/// After the gate: a failure Kani reports of the model's stub from the call on is a failed check
/// of the code's.
#[verifier::spinoff_prover]
pub proof fn lemma_kstub_k_after(k: Call, ks: Seq<KcItem>, ev: ISet<nat>, cont: Seq<Stmt>, kcs: KCfg,
    c1: Cfg, che_m: Seq<Ch>, chk_m: Seq<Ch>, chr_m: Seq<Ch>)
    requires
        kcorr(kcs, c1, ev),
        kcs.stubbed,
        kcs_ok(k, ks, ev),
        kst_oks(eaf_seg(k), ev),
        kst_oks(rest_seg(k, ks, cont), ev),
        che_m.len() == eaf_seg(k).len(),
        chk_m.len() == ks.len(),
        chr_m.len() == rest_seg(k, ks, cont).len(),
        kani_fails(run(c1, eaf_seg(k) + (seg_k(k, kc_models(ks)) + rest_seg(k, ks, cont)), che_m + (
            chk_m + chr_m))),
    ensures
        (match krun(kcs, eaf_seg(k), kchs(che_m)) {
            KOut::Ok(kc2) => krun(kkeeps(kc2, k, ks, ch_picks(chk_m)), rest_seg(k, ks, cont), kchs(
                chr_m)),
            o => o,
        }) is Fail,
{
    let ms = kc_models(ks);
    let eaf = eaf_seg(k);
    let kk = seg_k(k, ms);
    let rest = rest_seg(k, ks, cont);
    let picks = ch_picks(chk_m);
    lemma_mchs_kchs(che_m);
    lemma_mchs_kchs(chr_m);
    lemma_run_append(c1, eaf, kk + rest, che_m, chk_m + chr_m);
    lemma_krun_corr(kcs, c1, ev, eaf, kchs(che_m));
    if let SOut::Ok(c2) = run(c1, eaf, che_m) {
        let kc2 = krun(kcs, eaf, kchs(che_m))->Ok_0;
        lemma_run_append(c2, kk, rest, chk_m, chr_m);
        assert forall|j: int| 0 <= j < ms.len() implies (#[trigger] chk_m[j] is W) == (pick_chs(
            picks)[j] is W) by {
            assert(pick_chs(picks)[j] == pick_ch(ch_pick(chk_m[j])));
        }
        lemma_seg_k_choices(c2, k, ms, chk_m, pick_chs(picks));
        lemma_kkeeps_corr(kc2, c2, ev, k, ks, picks);
        let c3 = run(c2, kk, chk_m)->Ok_0;
        let kc3 = kkeeps(kc2, k, ks, picks);
        lemma_krun_corr(kc3, c3, ev, rest, kchs(chr_m));
    }
}

/// `krun_stub_k` on choices given in parts.
pub proof fn lemma_krun_stub_k_parts(kc0: KCfg, k: Call, ks: Seq<KcItem>, pre: Seq<Stmt>,
    cont: Seq<Stmt>, chp: Seq<u8>, che: Seq<u8>, chr: Seq<u8>, picks: Seq<u8>)
    requires chp.len() == pre.len(), che.len() == eaf_seg(k).len(),
    ensures
        krun_stub_k(kc0, k, ks, pre, cont, chp + (che + chr), picks) == (match krun(kc0, pre, chp) {
            KOut::Ok(kc) => if !kargs_known(k, kc) {
                KOut::Fail
            } else {
                match krun(KCfg { stubbed: true, ..kc }, eaf_seg(k), che) {
                    KOut::Ok(kc1) => krun(kkeeps(kc1, k, ks, picks), rest_seg(k, ks, cont), chr),
                    o => o,
                }
            },
            o => o,
        }),
{
    let chs = chp + (che + chr);
    let n = pre.len() as int;
    let ne = eaf_seg(k).len() as int;
    assert(chs.subrange(0, n) =~= chp);
    assert(chs.subrange(n, n + ne) =~= che);
    assert(chs.subrange(n + ne, chs.len() as int) =~= chr);
}

/// From a failure Kani reports of the model's program with the stub to a failed check of the
/// code's.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kstub_k_fails(k: Call, ks: Seq<KcItem>, ev: ISet<nat>, pre: Seq<Stmt>,
    cont: Seq<Stmt>, s0: KState, obj: usize, off: usize, ne: u8, st0: bool, chs2m: Seq<Ch>)
    requires
        kcs_ok(k, ks, ev),
        kst_oks(pre, ev),
        st0 || noexp(pre),
        kst_oks(eaf_seg(k), ev),
        kst_oks(rest_seg(k, ks, cont), ev),
        kinit(s0, obj, off, ne),
        forall|chp: Seq<u8>| chp.len() == pre.len() && #[trigger] krun(kcfgs(s0, st0), pre, chp) is Ok
            ==> kargs_known(k, krun(kcfgs(s0, st0), pre, chp)->Ok_0),
        chs2m.len() == pre.len() + call_stub_k(k, kc_models(ks)).len() + cont.len(),
        kani_fails(run(init_cfg(), pre + (call_stub_k(k, kc_models(ks)) + cont), chs2m)),
    ensures
        exists|chs2: Seq<u8>, picks: Seq<u8>| picks.len() == ks.len() && chs2.len() == pre.len()
            + eaf_seg(k).len() + rest_seg(k, ks, cont).len() && (#[trigger] krun_stub_k(kcfgs(s0,
            st0), k, ks, pre, cont, chs2, picks)) is Fail,
{
    let kc0 = kcfgs(s0, st0);
    let c0 = init_cfg();
    let ms = kc_models(ks);
    lemma_kinit_corr(s0, obj, off, ne, ev);
    lemma_kcfgs(s0, st0);
    let n = pre.len() as int;
    let ne2 = eaf_seg(k).len() as int;
    let nk = ks.len() as int;
    let eaf = eaf_seg(k);
    let kk = seg_k(k, ms);
    let rest = rest_seg(k, ks, cont);
    assert(call_stub_k(k, ms) + cont =~= eaf + (kk + rest));
    let chp_m = chs2m.subrange(0, n);
    let che_m = chs2m.subrange(n, n + ne2);
    let chk_m = chs2m.subrange(n + ne2, n + ne2 + nk);
    let chr_m = chs2m.subrange(n + ne2 + nk, chs2m.len() as int);
    assert(chs2m =~= chp_m + (che_m + (chk_m + chr_m)));
    lemma_mchs_kchs(chp_m);
    lemma_mchs_kchs(che_m);
    lemma_mchs_kchs(chr_m);
    let chp = kchs(chp_m);
    let che = kchs(che_m);
    let chr = kchs(chr_m);
    let picks = ch_picks(chk_m);
    let chs2 = chp + (che + chr);
    lemma_krun_stub_k_parts(kc0, k, ks, pre, cont, chp, che, chr, picks);
    lemma_run_append(c0, pre, eaf + (kk + rest), chp_m, che_m + (chk_m + chr_m));
    lemma_krun_corr(kc0, c0, ev, pre, chp);
    if let SOut::Ok(c1) = run(c0, pre, chp_m) {
        let kc1 = krun(kc0, pre, chp)->Ok_0;
        assert(kargs_known(k, kc1));
        let kcs = KCfg { stubbed: true, ..kc1 };
        assert forall|v: nat| #[trigger] kvar_at(kcs, c1, ev, v) by {
            assert(kvar_at(kc1, c1, ev, v));
            assert(ktag(kcs, v) == ktag(kc1, v));
        }
        assert(kcorr(kcs, c1, ev));
        lemma_kstub_k_after(k, ks, ev, cont, kcs, c1, che_m, chk_m, chr_m);
    }
    assert(krun_stub_k(kc0, k, ks, pre, cont, chs2, picks) is Fail);
}

/// **Stub soundness with keeps, for the code** (`theorem_stub_sound_k` for Kani's runs through the `k`-slot
/// monitor). Kani's runs of a program with `f`'s body and with `f`'s footprint stub, whose keeps
/// are the code's (`kkeep`: `fp_keep_new`): if some run of the program with the body fails a
/// check, some run of the program with the stub fails a check. The hypotheses: those of
/// `theorem_stub_sound_kcode`, the proof's with the keeps' checks (`proof_ok_k`), and kept
/// variables that are no protector variables. The call's hypothesis `call_ok_all` of the model
/// theorem is the stub's gate (`kargs_known`): a run of the prefix that reaches the call with an
/// argument unknown fails there.
pub proof fn theorem_stub_sound_kcode_k(k: Call, body: Seq<Stmt>, ks: Seq<KcItem>, fresh: bool,
    pv: ISet<nat>, ev: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, s0: KState, obj: usize, off: usize,
    ne: u8, chs: Seq<u8>, st0: bool)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, kc_models(ks)),
        proof_ok_k(k, body, kc_models(ks), fresh),
        prot_closed(body),
        stmts_ok(cont, pv),
        kcs_ok(k, ks, ev),
        kst_oks(pre, ev),
        st0 || noexp(pre),
        kst_oks(seg_e(k), ev),
        kst_oks(body, ev),
        kst_oks(seg_p(k), ev),
        kst_oks(cont, ev),
        fresh ==> forall|i: int| 0 <= i < pre.len() ==> !(#[trigger] pre[i] is Retag),
        kinit(s0, obj, off, ne),
        chs.len() == pre.len() + call_body_k(k, body, kc_models(ks)).len() + cont.len(),
        krun(kcfgs(s0, st0), pre + (call_body_k(k, body, kc_models(ks)) + cont), chs) is Fail,
    ensures
        exists|chs2: Seq<u8>, picks: Seq<u8>| picks.len() == ks.len() && chs2.len() == pre.len()
            + eaf_seg(k).len() + rest_seg(k, ks, cont).len() && (#[trigger] krun_stub_k(kcfgs(s0,
            st0), k, ks, pre, cont, chs2, picks)) is Fail,
{
    let kc0 = kcfgs(s0, st0);
    let n = pre.len();
    lemma_kst_oks_progs_k(k, body, ks, ev, pre, cont);
    if exists|chp: Seq<u8>| chp.len() == n && #[trigger] krun(kc0, pre, chp) is Ok && !kargs_known(k,
        krun(kc0, pre, chp)->Ok_0) {
        // The gate fails in that run.
        let chp = choose|chp: Seq<u8>| chp.len() == n && #[trigger] krun(kc0, pre, chp) is Ok
            && !kargs_known(k, krun(kc0, pre, chp)->Ok_0);
        let z = Seq::new((eaf_seg(k).len() + rest_seg(k, ks, cont).len()) as nat, |i: int| 6u8);
        let chs2 = chp + z;
        assert(chs2.subrange(0, n as int) =~= chp);
        let picks = Seq::new(ks.len(), |i: int| 1u8);
        assert(krun_stub_k(kc0, k, ks, pre, cont, chs2, picks) is Fail);
    } else {
        lemma_kcall_ok_all(k, fresh, ev, pre, s0, obj, off, ne, st0);
        let c0 = init_cfg();
        lemma_kinit_corr(s0, obj, off, ne, ev);
        lemma_kcfgs(s0, st0);
        let sb = pre + (call_body_k(k, body, kc_models(ks)) + cont);
        lemma_krun_corr(kc0, c0, ev, sb, chs);
        lemma_prot_closed(body);
        theorem_stub_sound_k(k, body, kc_models(ks), fresh, pv, pre, cont, mchs(chs));
        let chs2m = choose|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub_k(k, kc_models(ks)).len()
            + cont.len() && kani_fails(#[trigger] run(init_cfg(), pre + (call_stub_k(k, kc_models(ks))
            + cont), chs2));
        lemma_kstub_k_fails(k, ks, ev, pre, cont, s0, obj, off, ne, st0, chs2m);
    }
}

} // verus!
