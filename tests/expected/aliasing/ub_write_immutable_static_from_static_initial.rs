// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A raw pointer in a static's initial data points to an immutable static without interior
//! mutability, whose memory is read-only: a write through it is undefined behavior. Miri (Tree
//! Borrows): UB, "writing to allocN which is read-only".
#[derive(Clone, Copy)]
struct P(*const i32);
unsafe impl Sync for P {}

static IMM: i32 = 5;
static SI: P = P(&raw const IMM);

#[kani::proof]
fn ub_write_immutable_static_from_static_initial() {
    let p = SI.0 as *mut i32;
    unsafe { *p = 1 };
}
