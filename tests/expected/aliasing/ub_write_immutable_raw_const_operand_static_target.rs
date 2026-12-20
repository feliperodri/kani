// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A raw-pointer constant used as an operand points to an immutable static without interior
//! mutability, whose memory is read-only: a write through it is undefined behavior. Miri (Tree
//! Borrows): UB, "writing to allocN which is read-only".
static IMM: i32 = 5;
const CI: *const i32 = &raw const IMM;

#[kani::proof]
fn ub_write_immutable_raw_const_operand_static_target() {
    unsafe { *(CI as *mut i32) = 1 };
}
