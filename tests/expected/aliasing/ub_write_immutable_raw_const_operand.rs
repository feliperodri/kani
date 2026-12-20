// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A raw-pointer constant used as an operand points to a promoted value with the root tag of its
//! allocation, which the borrow rules let write, but the allocation is read-only: a write through
//! it is undefined behavior. Miri (Tree Borrows): UB, "writing to allocN which is read-only".
const CP: *const i32 = &9;

#[kani::proof]
fn ub_write_immutable_raw_const_operand() {
    unsafe { *(CP as *mut i32) = 1 };
}
