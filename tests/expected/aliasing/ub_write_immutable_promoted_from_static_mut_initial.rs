// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A `static mut` holds a pointer to a promoted constant, whose memory is read-only: a write
//! through the pointer read from it is undefined behavior. Miri (Tree Borrows): UB, "writing to
//! allocN which is read-only".
static mut SM: *const i32 = &11;

#[kani::proof]
fn ub_write_immutable_promoted_from_static_mut_initial() {
    let p = unsafe { SM } as *mut i32;
    unsafe { *p = 1 };
}
