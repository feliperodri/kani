// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Part A for the per-slot functions of the boolean `k`-slot code
//! (`kani_aliasing_watched_monitor_k!`, `../src/aliasing_watched_monitor_k.rs`): each computes
//! the slot function of `watched_impl.rs` and `watched_kspec.rs` (`check_fn`, `step_fn`,
//! `fill_fn`, `skip_end_fn`, `unprotect_fn`, `cand_fn`, `khead_slot`, `klatch_slot`) on the
//! slot, read as `watched_impl.rs`'s `WatchedSlot` (`kconv`). These are the functions the mask
//! code computes on each bit (`watched_impl_m.rs`), so the two versions agree slot by slot. The
//! functions on the whole state carry no specification here.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot as VSlot, check_fn, step_fn, fill_fn, cand_fn, unprotect_fn, slot_empty_fn,
    skip_end_fn,
};
use crate::watched_kspec::*;

include!("../src/aliasing_watched_monitor_k.rs");
kani_aliasing_watched_monitor_k!();

verus! {

/// A slot of the boolean code as `watched_impl.rs`'s slot.
pub open spec fn kconv(x: WatchedSlot) -> VSlot {
    VSlot {
        chosen: x.chosen,
        anc: x.anc,
        tree: x.tree,
        valid: x.valid,
        active: x.active,
        frozen: x.frozen,
        conflicted: x.conflicted,
        interior: x.interior,
        protected: x.protected,
        strong: x.strong,
        initialized: x.initialized,
        exposed: x.exposed,
        maybe_disabled: x.maybe_disabled,
        since_write: x.since_write,
        after_write: x.after_write,
    }
}

/// `fill_fn`, not opaque.
pub open spec fn kfill_open(x: VSlot, pick: bool, anc: u8, tree: u8, covers: bool,
    interior: bool, is_shared: bool, is_protected: bool, is_strong: bool, after_write: bool)
    -> VSlot {
    VSlot {
        chosen: x.chosen || pick,
        anc: if pick { anc } else { x.anc },
        tree: if pick { tree } else { x.tree },
        valid: x.valid || pick,
        active: x.active && !pick,
        frozen: (pick && is_shared) || (!pick && x.frozen),
        conflicted: x.conflicted && !pick,
        interior: (pick && interior) || (!pick && x.interior),
        protected: (pick && is_protected) || (!pick && x.protected),
        strong: (pick && is_protected && is_strong) || (!pick && x.strong),
        initialized: (pick && covers) || (!pick && x.initialized),
        exposed: x.exposed && !pick,
        maybe_disabled: x.maybe_disabled && !pick,
        since_write: x.since_write || pick,
        after_write: (pick && after_write) || (!pick && x.after_write),
    }
}

pub proof fn lemma_kfill_open(x: VSlot, pick: bool, anc: u8, tree: u8, covers: bool,
    interior: bool, is_shared: bool, is_protected: bool, is_strong: bool, after_write: bool)
    ensures
        kfill_open(x, pick, anc, tree, covers, interior, is_shared, is_protected, is_strong,
            after_write) == fill_fn(x, pick, anc, tree, covers, interior, is_shared, is_protected,
            is_strong, after_write),
{
    reveal(fill_fn);
}

/// `watched_slot_expose`.
pub open spec fn kexp_open(x: VSlot, yes: bool) -> VSlot {
    VSlot { exposed: x.exposed || yes, ..x }
}

} // verus!
