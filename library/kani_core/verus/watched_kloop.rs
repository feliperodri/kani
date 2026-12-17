// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Loops with a contract: what the instrumentation relies on from
//! `watched_loop_head`, `watched_loop_latch` and `watched_loop_usable`, stated on the `k`-slot
//! functions of `watched_kspec.rs` (which the mask code computes, `watched_impl_m.rs`), slot by
//! slot.
//!
//! - `lemma_khead_snapshot`: the state where the loop starts is a head state (the choices that
//!   keep every slot as it is), and the head's consistency check passes on it.
//! - `lemma_klatch_head`: a slot filled at entry that the latch check accepts, and that the
//!   iteration changed only as accesses can (`kmono`), has the permission of a head state whose
//!   consistency check passes. With the snapshot lemma this is the loop-head induction for the
//!   slots filled at entry.
//! - `lemma_kusable_stable`: once `W`'s local access fails, no later access, write
//!   bookkeeping, exposure or fill makes it pass again, so a failing `usable` clause at
//!   the latch is the failure of the access after the loop; only the end of `W`'s protector
//!   can, and that protector belongs to a frame that outlives the loop.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, unprotect_fn, slot_empty_fn, WATCHED_OK,
};
use crate::watched_compose::{slot_perm, slot_node, slot_ok};
use crate::watched_kspec::*;
use crate::watched_kcompose::lemma_m6_bit6;

verus! {

/// A slot's bits as the transitions keep them: a filled slot encodes a tag (`slot_ok`), and its
/// `active` bit (set only by a local write, which initializes) implies `initialized`.
pub open spec fn kraw_ok(x: WatchedSlot) -> bool {
    &&& x.chosen ==> slot_ok(x) && (x.active ==> x.initialized)
    &&& !x.chosen ==> x == slot_empty_fn()
}

pub open spec fn kall_raw_ok(s: KState) -> bool {
    &&& kraw_ok(s.w) && kraw_ok(s.t) && kraw_ok(s.e1)
    &&& kraw_ok(s.e2) && kraw_ok(s.e3) && kraw_ok(s.e4)
}

/// The mask of the valid slots.
pub open spec fn kvalid(s: KState) -> u8 {
    m6(s.w.valid, s.t.valid, s.e1.valid, s.e2.valid, s.e3.valid, s.e4.valid)
}

/// The snapshot slot is a head slot, and passes the head's check.
pub proof fn lemma_khead_snapshot_slot(e: WatchedSlot, common: bool, writers: bool, may: bool, init_ok: bool)
    requires
        kraw_ok(e),
    ensures
        khead_slot(e, common, writers, may, init_ok, e.valid, false, false, false, false) == e,
        khead_ok(e, e),
{
}

/// The state where the loop starts is a head state: `watched_loop_head` with the choices
/// `v_valid` = the valid slots and nothing else returns it, and its check passes.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_khead_snapshot(e: KState, common: u8, writers: u8, may: u8, inits: u8)
    requires
        kall_raw_ok(e),
    ensures
        khead(e, common, writers, may, inits, kvalid(e), 0u8, 0u8, 0u8, 0u8, false) == e,
        khead_result(e, e),
{
    hide(khead_slot);
    hide(khead_ok);
    hide(kraw_ok);
    lemma_m6_bit6(e.w.valid, e.t.valid, e.e1.valid, e.e2.valid, e.e3.valid, e.e4.valid);
    assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8 && 0u8 & 4u8 == 0u8 && 0u8 & 8u8 == 0u8 && 0u8
        & 16u8 == 0u8 && 0u8 & 32u8 == 0u8) by (bit_vector);
    lemma_khead_snapshot_slot(e.w, common & 1 != 0, writers & 1 != 0, may & 1 != 0, inits & 1 != 0);
    lemma_khead_snapshot_slot(e.t, common & 2 != 0, writers & 2 != 0, may & 2 != 0, inits & 2 != 0);
    lemma_khead_snapshot_slot(e.e1, common & 4 != 0, writers & 4 != 0, may & 4 != 0, inits & 4 != 0);
    lemma_khead_snapshot_slot(e.e2, common & 8 != 0, writers & 8 != 0, may & 8 != 0, inits & 8 != 0);
    lemma_khead_snapshot_slot(e.e3, common & 16 != 0, writers & 16 != 0, may & 16 != 0, inits & 16 != 0);
    lemma_khead_snapshot_slot(e.e4, common & 32 != 0, writers & 32 != 0, may & 32 != 0, inits & 32 != 0);
}

/// How an iteration can change a slot filled at entry: valid only goes from true to false; a
/// Disabled slot keeps its bits; while valid, Frozen, Active and conflicted stay; a slot
/// becomes Frozen only from Active; `initialized` only goes from false to true. Its tag, its
/// protector and its interior mutability stay (the protector of a slot filled at entry belongs
/// to a frame that outlives the loop). These are the transitions of `step_fn` with a passing
/// check (`lemma_kstep_mono`).
pub open spec fn kmono(e: WatchedSlot, x: WatchedSlot) -> bool {
    &&& x.chosen == e.chosen && x.anc == e.anc && x.tree == e.tree
    &&& x.protected == e.protected && x.strong == e.strong && x.interior == e.interior
    &&& x.valid ==> e.valid
    &&& x.valid && e.frozen ==> x.frozen && x.active == e.active
    &&& x.valid && e.active ==> x.active
    &&& x.valid && e.conflicted ==> x.conflicted
    &&& x.valid && x.frozen && !e.frozen ==> x.active
    &&& e.initialized ==> x.initialized
}

/// `kmono` is a preorder.
pub proof fn lemma_kmono_refl_trans(a: WatchedSlot, b: WatchedSlot, c: WatchedSlot)
    ensures
        kmono(a, a),
        kmono(a, b) && kmono(b, c) ==> kmono(a, c),
{
}

/// An access with a passing check moves a slot forward (`kmono`).
pub proof fn lemma_kstep_mono(x: WatchedSlot, local: bool, foreign: bool, wr: bool)
    requires
        slot_ok(x),
        !(local && foreign),
        check_fn(x, local, foreign, wr) == WATCHED_OK,
    ensures
        kmono(x, step_fn(x, local, foreign, wr)),
{
}

/// The latch check accepts a slot that moved forward only if the slot has the permission of a
/// head state whose check passes: `watched_loop_head`'s choices `v_*` = the slot's bits give
/// that state.
pub proof fn lemma_klatch_head(e: WatchedSlot, x: WatchedSlot, common: bool, writers: bool,
    may: bool, init_ok: bool)
    requires
        e.chosen,
        kraw_ok(e),
        kraw_ok(x),
        kmono(e, x),
        klatch_slot(x, e, common, writers, may, init_ok),
    ensures
        ({
            let h = if x.valid {
                khead_slot(e, common, writers, may, init_ok, x.valid, x.active, x.frozen, x.conflicted,
                    x.initialized)
            } else {
                khead_slot(e, common, writers, may, init_ok, false, false, false, false, x.initialized)
            };
            &&& khead_ok(e, h)
            &&& slot_perm(h) == slot_perm(x)
            &&& h.initialized == x.initialized
            &&& slot_node(h) == slot_node(x)
            &&& x.valid ==> h == (WatchedSlot { maybe_disabled: h.maybe_disabled, exposed: h.exposed,
                since_write: h.since_write, after_write: h.after_write, ..x })
        }),
{
}

/// Once `W`'s local access of a kind fails, every access that passes keeps it failing.
pub proof fn lemma_kusable_stable(x: WatchedSlot, local: bool, foreign: bool, w2: bool, wr: bool)
    requires
        check_fn(x, true, false, wr) != WATCHED_OK,
    ensures
        check_fn(step_fn(x, local, foreign, w2), true, false, wr) != WATCHED_OK,
        check_fn(kwrote_slot(x, true), true, false, wr) != WATCHED_OK,
        check_fn(kwrote_slot(x, false), true, false, wr) != WATCHED_OK,
        check_fn(kexp_slot(x), true, false, wr) != WATCHED_OK,
        check_fn(WatchedSlot { maybe_disabled: true, ..x }, true, false, wr) != WATCHED_OK,
{
}

/// Exposure of a slot (`kexpose`'s change of one slot).
pub open spec fn kexp_slot(x: WatchedSlot) -> WatchedSlot {
    WatchedSlot { exposed: true, ..x }
}

/// The `usable` clause is `W`'s local check in `s` when `W` is above the pointer in the
/// allocation's tree and the check passed in `e` (`Action::LoopUsable` in `check_aliasing.rs`).
pub proof fn lemma_kusable_is_check(s: KState, e: KState, tag: u8, wr: bool)
    ensures
        ({
            let main = if s.tree_count == 0 {
                tag <= 0xCD
            } else {
                tag <= 0xCD && ktree_of(s, tag) == 0
            };
            let in_w = main && kbelow(tag) & 1 != 0 && e.w.chosen;
            kusable(s, e, tag, wr) == (if in_w && check_fn(e.w, true, false, wr) == WATCHED_OK {
                check_fn(s.w, true, false, wr)
            } else {
                WATCHED_OK
            })
        }),
{
}


// =============================================================================================
// Theorem 21: the head covers every state where an iteration ends (the loop-head induction)
// =============================================================================================

/// Slot `y` stands for slot `x`: the same tag, ancestors, tree and node, and the same bits while
/// `x` is valid (a Disabled slot's other bits change nothing: its checks and steps depend only on
/// its being Disabled).
pub open spec fn kseq(x: WatchedSlot, y: WatchedSlot) -> bool {
    &&& y.chosen == x.chosen && y.anc == x.anc && y.tree == x.tree
    &&& slot_node(y) == slot_node(x)
    &&& y.interior == x.interior
}

/// Slot `y` behaves as slot `x`: the same bits, except those no check or step reads: a Disabled
/// slot's `active`, `frozen` and `conflicted`, and a Frozen slot's `active` unless it is
/// interior-mutable.
pub open spec fn ksim(x: WatchedSlot, y: WatchedSlot) -> bool {
    &&& y.chosen == x.chosen && y.anc == x.anc && y.tree == x.tree
    &&& y.valid == x.valid && y.interior == x.interior && y.protected == x.protected
    &&& y.strong == x.strong && y.initialized == x.initialized
    &&& x.valid ==> y.frozen == x.frozen && y.conflicted == x.conflicted
    &&& x.valid && (!x.frozen || x.interior) ==> y.active == x.active
}

/// How the code changes a slot filled at entry when its protector does not end: valid only
/// goes from true to false; Frozen, Active and conflicted stay while valid; a slot becomes Frozen
/// only while Active; `initialized` only goes from false to true; its tag, protector and interior
/// mutability stay. Unlike `kmono`, this holds for every step the code takes, whatever the
/// slot's own check (`lemma_kfw_step`).
pub open spec fn kmono2(e: WatchedSlot, x: WatchedSlot) -> bool {
    &&& x.chosen == e.chosen && x.anc == e.anc && x.tree == e.tree
    &&& x.protected == e.protected && x.strong == e.strong && x.interior == e.interior
    &&& x.valid ==> e.valid
    &&& x.valid && e.frozen ==> x.frozen
    &&& x.valid && e.active ==> x.active
    &&& x.valid && e.conflicted ==> x.conflicted
    &&& x.valid && x.frozen && !e.frozen ==> x.active
    &&& e.initialized ==> x.initialized
}

/// `kmono2` is a preorder.
pub proof fn lemma_kmono2_refl_trans(a: WatchedSlot, b: WatchedSlot, c: WatchedSlot)
    ensures
        kmono2(a, a),
        kmono2(a, b) && kmono2(b, c) ==> kmono2(a, c),
{
}

/// The latch check accepts a slot that the code moved forward (`kmono2`) only if the slot has
/// the node of a head slot whose check passes.
pub proof fn lemma_klatch_head2(e: WatchedSlot, x: WatchedSlot, common: bool, writers: bool,
    may: bool, init_ok: bool)
    requires
        e.chosen,
        kraw_ok(e),
        kraw_ok(x),
        kmono2(e, x),
        klatch_slot(x, e, common, writers, may, init_ok),
    ensures
        ({
            let h = khead_slot(e, common, writers, may, init_ok, x.valid, x.valid && x.active, x.valid
                && x.frozen, x.valid && x.conflicted, x.initialized);
            &&& khead_ok(e, h)
            &&& slot_node(h) == slot_node(x)
            &&& kseq(x, h)
            &&& ksim(x, h)
        }),
{
}

/// The head's choices that reproduce the slots of `x`.
pub open spec fn kv_active(x: KState) -> u8 {
    m6(x.w.valid && x.w.active, x.t.valid && x.t.active, x.e1.valid && x.e1.active, x.e2.valid
        && x.e2.active, x.e3.valid && x.e3.active, x.e4.valid && x.e4.active)
}

pub open spec fn kv_frozen(x: KState) -> u8 {
    m6(x.w.valid && x.w.frozen, x.t.valid && x.t.frozen, x.e1.valid && x.e1.frozen, x.e2.valid
        && x.e2.frozen, x.e3.valid && x.e3.frozen, x.e4.valid && x.e4.frozen)
}

pub open spec fn kv_conflicted(x: KState) -> u8 {
    m6(x.w.valid && x.w.conflicted, x.t.valid && x.t.conflicted, x.e1.valid && x.e1.conflicted,
        x.e2.valid && x.e2.conflicted, x.e3.valid && x.e3.conflicted, x.e4.valid
        && x.e4.conflicted)
}

pub open spec fn kv_init(x: KState) -> u8 {
    m6(x.w.initialized, x.t.initialized, x.e1.initialized, x.e2.initialized, x.e3.initialized,
        x.e4.initialized)
}

/// The head state that stands for `x`, the state where an iteration ends: `watched_loop_head`
/// of the snapshot `e`, with the choices of `x`'s slots.
pub open spec fn khv(e: KState, x: KState, common: u8, writers: u8, may: u8, inits: u8) -> KState {
    khead(e, common, writers, may, inits, kvalid(x), kv_active(x), kv_frozen(x), kv_conflicted(x),
        kv_init(x), x.unknown_exposed)
}

/// One slot of theorem 21.
pub proof fn lemma_khv_slot(e: WatchedSlot, x: WatchedSlot, common: bool, writers: bool,
    may: bool, init_ok: bool)
    requires
        kraw_ok(e),
        e.chosen ==> kraw_ok(x) && kmono2(e, x),
        e.chosen ==> klatch_slot(x, e, common, writers, may, init_ok),
    ensures
        ({
            let h = khead_slot(e, common, writers, may, init_ok, x.valid, x.valid && x.active, x.valid
                && x.frozen, x.valid && x.conflicted, x.initialized);
            &&& khead_ok(e, h)
            &&& e.chosen ==> kseq(x, h) && ksim(x, h)
            &&& !e.chosen ==> h == e
        }),
{
    if e.chosen {
        lemma_klatch_head2(e, x, common, writers, may, init_ok);
    }
}

/// The bits of the head's choices for `x`, slot by slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kv_bits(x: KState)
    ensures
        (kvalid(x) & 1 != 0) == x.w.valid && (kvalid(x) & 2 != 0) == x.t.valid,
        (kvalid(x) & 4 != 0) == x.e1.valid && (kvalid(x) & 8 != 0) == x.e2.valid,
        (kvalid(x) & 16 != 0) == x.e3.valid && (kvalid(x) & 32 != 0) == x.e4.valid,
        (kv_active(x) & 1 != 0) == (x.w.valid && x.w.active),
        (kv_active(x) & 2 != 0) == (x.t.valid && x.t.active),
        (kv_active(x) & 4 != 0) == (x.e1.valid && x.e1.active),
        (kv_active(x) & 8 != 0) == (x.e2.valid && x.e2.active),
        (kv_active(x) & 16 != 0) == (x.e3.valid && x.e3.active),
        (kv_active(x) & 32 != 0) == (x.e4.valid && x.e4.active),
        (kv_frozen(x) & 1 != 0) == (x.w.valid && x.w.frozen),
        (kv_frozen(x) & 2 != 0) == (x.t.valid && x.t.frozen),
        (kv_frozen(x) & 4 != 0) == (x.e1.valid && x.e1.frozen),
        (kv_frozen(x) & 8 != 0) == (x.e2.valid && x.e2.frozen),
        (kv_frozen(x) & 16 != 0) == (x.e3.valid && x.e3.frozen),
        (kv_frozen(x) & 32 != 0) == (x.e4.valid && x.e4.frozen),
        (kv_conflicted(x) & 1 != 0) == (x.w.valid && x.w.conflicted),
        (kv_conflicted(x) & 2 != 0) == (x.t.valid && x.t.conflicted),
        (kv_conflicted(x) & 4 != 0) == (x.e1.valid && x.e1.conflicted),
        (kv_conflicted(x) & 8 != 0) == (x.e2.valid && x.e2.conflicted),
        (kv_conflicted(x) & 16 != 0) == (x.e3.valid && x.e3.conflicted),
        (kv_conflicted(x) & 32 != 0) == (x.e4.valid && x.e4.conflicted),
        (kv_init(x) & 1 != 0) == x.w.initialized && (kv_init(x) & 2 != 0) == x.t.initialized,
        (kv_init(x) & 4 != 0) == x.e1.initialized && (kv_init(x) & 8 != 0) == x.e2.initialized,
        (kv_init(x) & 16 != 0) == x.e3.initialized && (kv_init(x) & 32 != 0)
            == x.e4.initialized,
{
    hide(m6);
    lemma_m6_bit6(x.w.valid, x.t.valid, x.e1.valid, x.e2.valid, x.e3.valid, x.e4.valid);
    lemma_m6_bit6(x.w.valid && x.w.active, x.t.valid && x.t.active, x.e1.valid && x.e1.active,
        x.e2.valid && x.e2.active, x.e3.valid && x.e3.active, x.e4.valid && x.e4.active);
    lemma_m6_bit6(x.w.valid && x.w.frozen, x.t.valid && x.t.frozen, x.e1.valid && x.e1.frozen,
        x.e2.valid && x.e2.frozen, x.e3.valid && x.e3.frozen, x.e4.valid && x.e4.frozen);
    lemma_m6_bit6(x.w.valid && x.w.conflicted, x.t.valid && x.t.conflicted, x.e1.valid
        && x.e1.conflicted, x.e2.valid && x.e2.conflicted, x.e3.valid && x.e3.conflicted,
        x.e4.valid && x.e4.conflicted);
    lemma_m6_bit6(x.w.initialized, x.t.initialized, x.e1.initialized, x.e2.initialized,
        x.e3.initialized, x.e4.initialized);
}

/// `khv`'s slots and fields.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_khv_fields(e: KState, x: KState, common: u8, writers: u8, may: u8, inits: u8)
    ensures
        ({
            let h = khv(e, x, common, writers, may, inits);
            &&& h.w == khead_slot(e.w, common & 1 != 0, writers & 1 != 0, may & 1 != 0, inits & 1 != 0, kvalid(x)
                & 1 != 0, kv_active(x) & 1 != 0, kv_frozen(x) & 1 != 0, kv_conflicted(x) & 1 != 0,
                kv_init(x) & 1 != 0)
            &&& h.t == khead_slot(e.t, common & 2 != 0, writers & 2 != 0, may & 2 != 0, inits & 2 != 0, kvalid(x)
                & 2 != 0, kv_active(x) & 2 != 0, kv_frozen(x) & 2 != 0, kv_conflicted(x) & 2 != 0,
                kv_init(x) & 2 != 0)
            &&& h.e1 == khead_slot(e.e1, common & 4 != 0, writers & 4 != 0, may & 4 != 0, inits & 4 != 0, kvalid(x)
                & 4 != 0, kv_active(x) & 4 != 0, kv_frozen(x) & 4 != 0, kv_conflicted(x) & 4 != 0,
                kv_init(x) & 4 != 0)
            &&& h.e2 == khead_slot(e.e2, common & 8 != 0, writers & 8 != 0, may & 8 != 0, inits & 8 != 0, kvalid(x)
                & 8 != 0, kv_active(x) & 8 != 0, kv_frozen(x) & 8 != 0, kv_conflicted(x) & 8 != 0,
                kv_init(x) & 8 != 0)
            &&& h.e3 == khead_slot(e.e3, common & 16 != 0, writers & 16 != 0, may & 16 != 0, inits & 16 != 0,
                kvalid(x) & 16 != 0, kv_active(x) & 16 != 0, kv_frozen(x) & 16 != 0,
                kv_conflicted(x) & 16 != 0, kv_init(x) & 16 != 0)
            &&& h.e4 == khead_slot(e.e4, common & 32 != 0, writers & 32 != 0, may & 32 != 0, inits & 32 != 0,
                kvalid(x) & 32 != 0, kv_active(x) & 32 != 0, kv_frozen(x) & 32 != 0,
                kv_conflicted(x) & 32 != 0, kv_init(x) & 32 != 0)
            &&& h.lost == e.lost
            &&& h.unknown_exposed == (e.unknown_exposed || x.unknown_exposed)
            &&& h.expose_slots == e.expose_slots && h.tree_count == e.tree_count
        }),
{
    hide(khead_slot);
    hide(m6);
}

/// Theorem 21 for slot `w`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cover_w(e: KState, x: KState, common: u8, writers: u8, may: u8, inits: u8)
    requires
        kraw_ok(e.w),
        e.w.chosen ==> kraw_ok(x.w) && kmono2(e.w, x.w),
        e.w.chosen ==> klatch_slot(x.w, e.w, common & 1 != 0, writers & 1 != 0, may & 1
            != 0, inits & 1
            != 0),
    ensures
        khead_ok(e.w, khv(e, x, common, writers, may, inits).w),
        e.w.chosen ==> kseq(x.w, khv(e, x, common, writers, may, inits).w),
        e.w.chosen ==> ksim(x.w, khv(e, x, common, writers, may, inits).w),
        !e.w.chosen ==> khv(e, x, common, writers, may, inits).w == e.w,
{
    hide(khead_slot);
    hide(khead_ok);
    hide(kraw_ok);
    hide(kmono2);
    hide(klatch_slot);
    hide(kseq);
    hide(khv);
    hide(m6);
    hide(kvalid);
    hide(kv_active);
    hide(kv_frozen);
    hide(kv_conflicted);
    hide(kv_init);
    lemma_khv_fields(e, x, common, writers, may, inits);
    lemma_kv_bits(x);
    lemma_khv_slot(e.w, x.w, common & 1 != 0, writers & 1 != 0, may & 1 != 0, inits & 1 != 0);
}

/// Theorem 21 for slot `t`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cover_t(e: KState, x: KState, common: u8, writers: u8, may: u8, inits: u8)
    requires
        kraw_ok(e.t),
        e.t.chosen ==> kraw_ok(x.t) && kmono2(e.t, x.t),
        e.t.chosen ==> klatch_slot(x.t, e.t, common & 2 != 0, writers & 2 != 0, may & 2
            != 0, inits & 2
            != 0),
    ensures
        khead_ok(e.t, khv(e, x, common, writers, may, inits).t),
        e.t.chosen ==> kseq(x.t, khv(e, x, common, writers, may, inits).t),
        e.t.chosen ==> ksim(x.t, khv(e, x, common, writers, may, inits).t),
        !e.t.chosen ==> khv(e, x, common, writers, may, inits).t == e.t,
{
    hide(khead_slot);
    hide(khead_ok);
    hide(kraw_ok);
    hide(kmono2);
    hide(klatch_slot);
    hide(kseq);
    hide(khv);
    hide(m6);
    hide(kvalid);
    hide(kv_active);
    hide(kv_frozen);
    hide(kv_conflicted);
    hide(kv_init);
    lemma_khv_fields(e, x, common, writers, may, inits);
    lemma_kv_bits(x);
    lemma_khv_slot(e.t, x.t, common & 2 != 0, writers & 2 != 0, may & 2 != 0, inits & 2 != 0);
}

/// Theorem 21 for slot `e1`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cover_e1(e: KState, x: KState, common: u8, writers: u8, may: u8, inits: u8)
    requires
        kraw_ok(e.e1),
        e.e1.chosen ==> kraw_ok(x.e1) && kmono2(e.e1, x.e1),
        e.e1.chosen ==> klatch_slot(x.e1, e.e1, common & 4 != 0, writers & 4 != 0, may & 4
            != 0, inits & 4
            != 0),
    ensures
        khead_ok(e.e1, khv(e, x, common, writers, may, inits).e1),
        e.e1.chosen ==> kseq(x.e1, khv(e, x, common, writers, may, inits).e1),
        e.e1.chosen ==> ksim(x.e1, khv(e, x, common, writers, may, inits).e1),
        !e.e1.chosen ==> khv(e, x, common, writers, may, inits).e1 == e.e1,
{
    hide(khead_slot);
    hide(khead_ok);
    hide(kraw_ok);
    hide(kmono2);
    hide(klatch_slot);
    hide(kseq);
    hide(khv);
    hide(m6);
    hide(kvalid);
    hide(kv_active);
    hide(kv_frozen);
    hide(kv_conflicted);
    hide(kv_init);
    lemma_khv_fields(e, x, common, writers, may, inits);
    lemma_kv_bits(x);
    lemma_khv_slot(e.e1, x.e1, common & 4 != 0, writers & 4 != 0, may & 4 != 0, inits & 4 != 0);
}

/// Theorem 21 for slot `e2`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cover_e2(e: KState, x: KState, common: u8, writers: u8, may: u8, inits: u8)
    requires
        kraw_ok(e.e2),
        e.e2.chosen ==> kraw_ok(x.e2) && kmono2(e.e2, x.e2),
        e.e2.chosen ==> klatch_slot(x.e2, e.e2, common & 8 != 0, writers & 8 != 0, may & 8
            != 0, inits & 8
            != 0),
    ensures
        khead_ok(e.e2, khv(e, x, common, writers, may, inits).e2),
        e.e2.chosen ==> kseq(x.e2, khv(e, x, common, writers, may, inits).e2),
        e.e2.chosen ==> ksim(x.e2, khv(e, x, common, writers, may, inits).e2),
        !e.e2.chosen ==> khv(e, x, common, writers, may, inits).e2 == e.e2,
{
    hide(khead_slot);
    hide(khead_ok);
    hide(kraw_ok);
    hide(kmono2);
    hide(klatch_slot);
    hide(kseq);
    hide(khv);
    hide(m6);
    hide(kvalid);
    hide(kv_active);
    hide(kv_frozen);
    hide(kv_conflicted);
    hide(kv_init);
    lemma_khv_fields(e, x, common, writers, may, inits);
    lemma_kv_bits(x);
    lemma_khv_slot(e.e2, x.e2, common & 8 != 0, writers & 8 != 0, may & 8 != 0, inits & 8 != 0);
}

/// Theorem 21 for slot `e3`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cover_e3(e: KState, x: KState, common: u8, writers: u8, may: u8, inits: u8)
    requires
        kraw_ok(e.e3),
        e.e3.chosen ==> kraw_ok(x.e3) && kmono2(e.e3, x.e3),
        e.e3.chosen ==> klatch_slot(x.e3, e.e3, common & 16 != 0, writers & 16 != 0, may & 16
            != 0, inits & 16
            != 0),
    ensures
        khead_ok(e.e3, khv(e, x, common, writers, may, inits).e3),
        e.e3.chosen ==> kseq(x.e3, khv(e, x, common, writers, may, inits).e3),
        e.e3.chosen ==> ksim(x.e3, khv(e, x, common, writers, may, inits).e3),
        !e.e3.chosen ==> khv(e, x, common, writers, may, inits).e3 == e.e3,
{
    hide(khead_slot);
    hide(khead_ok);
    hide(kraw_ok);
    hide(kmono2);
    hide(klatch_slot);
    hide(kseq);
    hide(khv);
    hide(m6);
    hide(kvalid);
    hide(kv_active);
    hide(kv_frozen);
    hide(kv_conflicted);
    hide(kv_init);
    lemma_khv_fields(e, x, common, writers, may, inits);
    lemma_kv_bits(x);
    lemma_khv_slot(e.e3, x.e3, common & 16 != 0, writers & 16 != 0, may & 16 != 0, inits & 16 != 0);
}

/// Theorem 21 for slot `e4`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cover_e4(e: KState, x: KState, common: u8, writers: u8, may: u8, inits: u8)
    requires
        kraw_ok(e.e4),
        e.e4.chosen ==> kraw_ok(x.e4) && kmono2(e.e4, x.e4),
        e.e4.chosen ==> klatch_slot(x.e4, e.e4, common & 32 != 0, writers & 32 != 0, may & 32
            != 0, inits & 32
            != 0),
    ensures
        khead_ok(e.e4, khv(e, x, common, writers, may, inits).e4),
        e.e4.chosen ==> kseq(x.e4, khv(e, x, common, writers, may, inits).e4),
        e.e4.chosen ==> ksim(x.e4, khv(e, x, common, writers, may, inits).e4),
        !e.e4.chosen ==> khv(e, x, common, writers, may, inits).e4 == e.e4,
{
    hide(khead_slot);
    hide(khead_ok);
    hide(kraw_ok);
    hide(kmono2);
    hide(klatch_slot);
    hide(kseq);
    hide(khv);
    hide(m6);
    hide(kvalid);
    hide(kv_active);
    hide(kv_frozen);
    hide(kv_conflicted);
    hide(kv_init);
    lemma_khv_fields(e, x, common, writers, may, inits);
    lemma_kv_bits(x);
    lemma_khv_slot(e.e4, x.e4, common & 32 != 0, writers & 32 != 0, may & 32 != 0, inits & 32 != 0);
}

/// Theorem 21 (the loop induction, code level). Take the snapshot `e` of a loop's entry and a
/// state `x` where an iteration ends, whose slots filled at entry moved only forward (`kmono`,
/// as accesses move them; their protectors belong to frames that outlive the loop), with `lost`
/// and `unknown_exposed` only set since `e` (they are never cleared). If the latch check passes,
/// then `khv(e, x)`, a state `watched_loop_head` produces from `e` with some choices, passes the
/// head's check and stands for `x`: every slot filled at entry has `x`'s tag, node and bits, the
/// other slots are free, and `lost` and `unknown_exposed` are `x`'s. So by induction
/// on iterations every state the loop reaches at its head is a head state, up to the slots an
/// earlier iteration filled and the bookkeeping the head forgets.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn theorem_khead_cover(e: KState, x: KState, common: u8, writers: u8, may: u8, inits: u8)
    requires
        kall_raw_ok(e),
        e.w.chosen ==> kraw_ok(x.w) && kmono2(e.w, x.w),
        e.t.chosen ==> kraw_ok(x.t) && kmono2(e.t, x.t),
        e.e1.chosen ==> kraw_ok(x.e1) && kmono2(e.e1, x.e1),
        e.e2.chosen ==> kraw_ok(x.e2) && kmono2(e.e2, x.e2),
        e.e3.chosen ==> kraw_ok(x.e3) && kmono2(e.e3, x.e3),
        e.e4.chosen ==> kraw_ok(x.e4) && kmono2(e.e4, x.e4),
        e.lost ==> x.lost,
        e.unknown_exposed ==> x.unknown_exposed,
        klatch(x, e, common, writers, may, inits),
    ensures
        ({
            let h = khv(e, x, common, writers, may, inits);
            &&& khead_result(e, h)
            &&& e.w.chosen ==> kseq(x.w, h.w) && ksim(x.w, h.w)
            &&& e.t.chosen ==> kseq(x.t, h.t) && ksim(x.t, h.t)
            &&& e.e1.chosen ==> kseq(x.e1, h.e1) && ksim(x.e1, h.e1)
            &&& e.e2.chosen ==> kseq(x.e2, h.e2) && ksim(x.e2, h.e2)
            &&& e.e3.chosen ==> kseq(x.e3, h.e3) && ksim(x.e3, h.e3)
            &&& e.e4.chosen ==> kseq(x.e4, h.e4) && ksim(x.e4, h.e4)
            &&& !e.w.chosen ==> h.w == e.w
            &&& !e.t.chosen ==> h.t == e.t
            &&& !e.e1.chosen ==> h.e1 == e.e1
            &&& !e.e2.chosen ==> h.e2 == e.e2
            &&& !e.e3.chosen ==> h.e3 == e.e3
            &&& !e.e4.chosen ==> h.e4 == e.e4
            &&& h.lost == x.lost
            &&& h.unknown_exposed == x.unknown_exposed
            &&& h.expose_slots == e.expose_slots && h.tree_count == e.tree_count
        }),
{
    hide(khead_slot);
    hide(khead_ok);
    hide(kraw_ok);
    hide(kmono2);
    hide(klatch_slot);
    hide(kseq);
    hide(ksim);
    hide(khv);
    lemma_khv_fields(e, x, common, writers, may, inits);
    lemma_cover_w(e, x, common, writers, may, inits);
    lemma_cover_t(e, x, common, writers, may, inits);
    lemma_cover_e1(e, x, common, writers, may, inits);
    lemma_cover_e2(e, x, common, writers, may, inits);
    lemma_cover_e3(e, x, common, writers, may, inits);
    lemma_cover_e4(e, x, common, writers, may, inits);
}

} // verus!
