// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A copy into a promoted value's memory (a counted access of the copy's destination) through a
//! raw-pointer constant, which has the root tag of the allocation, so the borrow rules let it
//! write, but the allocation is read-only: undefined behavior whatever the pointer's tag (Miri: UB,
//! "writing to allocN which is read-only").

const P: *const i32 = &4;

#[cfg_attr(kani, kani::proof)]
fn main() {
    let src = 5i32;
    unsafe { std::ptr::copy_nonoverlapping(&raw const src, P as *mut i32, 1) };
}
