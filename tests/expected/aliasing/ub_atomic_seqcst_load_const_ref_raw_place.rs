// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A `SeqCst` atomic load through a raw pointer made from the place of a constant's reference, whose
//! target is read-only. Miri (Tree Borrows): UB, "non-relaxed atomic load operations cannot be performed on read-only
//! memory".
use std::sync::atomic::{AtomicI32, Ordering};

const CR: &i32 = &5;

#[kani::proof]
fn ub_atomic_seqcst_load_const_ref_raw_place() {
    let a = unsafe { AtomicI32::from_ptr(&raw const *CR as *mut i32) };
    assert!(a.load(Ordering::SeqCst) == 5);
}
