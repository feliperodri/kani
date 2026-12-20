// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A one-field union in a static's initial data holds a pointer to an immutable static, whose
//! memory is read-only: a write through it is undefined behavior. Miri (Tree Borrows): UB,
//! "writing to allocN which is read-only".
#[derive(Clone, Copy)]
union UP {
    p: *const i32,
}
unsafe impl Sync for UP {}

static IMM: i32 = 5;
static SU: UP = UP { p: &raw const IMM };

#[kani::proof]
fn ub_write_immutable_union_in_static_initial() {
    unsafe { *(SU.p as *mut i32) = 1 };
}
