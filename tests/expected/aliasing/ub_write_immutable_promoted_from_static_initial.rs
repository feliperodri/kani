// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A raw pointer in a static's initial data points to a promoted constant with the root tag of
//! its allocation, which the borrow rules let write, but the allocation is read-only: a write
//! through the pointer is undefined behavior. Miri (Tree Borrows): UB, "writing to allocN which is
//! read-only".
#[derive(Clone, Copy)]
struct P(*const i32);
unsafe impl Sync for P {}

static SP: P = P(&7);

#[kani::proof]
fn ub_write_immutable_promoted_from_static_initial() {
    let p = SP.0 as *mut i32;
    unsafe { *p = 1 };
}
