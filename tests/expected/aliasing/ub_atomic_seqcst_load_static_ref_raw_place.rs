// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A `SeqCst` atomic load through a raw pointer made from the place of a reference in a static's
//! initial data, without a retag: the pointer has the root tag of the promoted value, whose memory
//! is read-only. Miri (Tree Borrows): UB, "non-relaxed atomic load operations cannot be performed on read-only
//! memory".
use std::sync::atomic::{AtomicI32, Ordering};

static SR: &i32 = &6;

#[kani::proof]
fn ub_atomic_seqcst_load_static_ref_raw_place() {
    let a = unsafe { AtomicI32::from_ptr(&raw const *SR as *mut i32) };
    assert!(a.load(Ordering::SeqCst) == 6);
}
