// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ub_write_immutable_static_from_static_initial`: the pointer in the static's initial data
//! points to a `static mut`, whose memory is writable, so the write through it is fine. Miri (Tree
//! Borrows): no UB.
static mut BUF: i32 = 0;
static mut P: *mut i32 = &raw mut BUF;

#[kani::proof]
fn ok_static_mut_target_from_static_initial_write() {
    unsafe { *P = 1 };
    assert!(unsafe { *(&raw const BUF) } == 1);
}
