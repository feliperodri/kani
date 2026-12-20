// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A promoted constant's reference cast to `&AtomicI32`, then a `SeqCst` load: the shared reference
//! to an `UnsafeCell` lets it read, but the memory is read-only. Miri (Tree Borrows): UB, "non-relaxed atomic load operations cannot be performed on read-only
//! memory".
use std::sync::atomic::{AtomicI32, Ordering};

#[kani::proof]
fn ub_atomic_seqcst_load_promoted_ref() {
    let a: &AtomicI32 = unsafe { &*(&7 as *const i32 as *const AtomicI32) };
    assert!(a.load(Ordering::SeqCst) == 7);
}
