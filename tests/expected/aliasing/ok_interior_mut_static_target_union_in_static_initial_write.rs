// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ub_write_immutable_union_in_static_initial`: the pointer in the union points to a static
//! with interior mutability, whose memory is writable. Miri (Tree Borrows): no UB.
use std::sync::atomic::{AtomicI32, Ordering};

#[derive(Clone, Copy)]
union UP {
    p: *const AtomicI32,
}
unsafe impl Sync for UP {}

static A: AtomicI32 = AtomicI32::new(0);
static SU: UP = UP { p: &raw const A };

#[kani::proof]
fn ok_interior_mut_static_target_union_in_static_initial_write() {
    unsafe { *(SU.p as *mut i32) = 3 };
    assert!(A.load(Ordering::Relaxed) == 3);
}
