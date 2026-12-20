// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A raw pointer field of a constant points to a promoted value with the root tag of its
//! allocation, which is read-only: a write through it is undefined behavior. Miri (Tree Borrows):
//! UB, "writing to allocN which is read-only".
#[derive(Clone, Copy)]
struct P(*const i32);
unsafe impl Sync for P {}

const CP: P = P(&9);

#[kani::proof]
fn ub_write_immutable_promoted_from_const_field() {
    let p = CP.0 as *mut i32;
    unsafe { *p = 1 };
}
