// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A `SeqCst` atomic load through a pointer in a static's initial data to a promoted constant: the
//! borrow rules let it read (the root tag), but a load whose ordering is not `Relaxed` needs
//! writable memory, and the promoted constant's is read-only. Miri (Tree Borrows): UB, "non-relaxed atomic load operations cannot be performed on read-only
//! memory".
use std::sync::atomic::{AtomicI32, Ordering};

#[derive(Clone, Copy)]
struct P(*const i32);
unsafe impl Sync for P {}

static SP: P = P(&7);

#[kani::proof]
fn ub_atomic_seqcst_load_promoted_from_static_initial() {
    let a = unsafe { AtomicI32::from_ptr(SP.0 as *mut i32) };
    assert!(a.load(Ordering::SeqCst) == 7);
}
