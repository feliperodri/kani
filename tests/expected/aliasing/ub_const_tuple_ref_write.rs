// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared reference taken out of a constant, cast to a mutable pointer and written through: the
//! reference only has read permission (Miri reports first that the constant's memory is read-only).
//! The checks give the constant's references the root tag of their targets, so they see the write
//! through the frozen reference.
#![allow(invalid_reference_casting)]
const VAL: &u8 = &7;
const PAIR: (&u8, u8) = (VAL, 0);

#[kani::proof]
fn ub_const_tuple_ref_write() {
    let pair = PAIR;
    let p = pair.0 as *const u8 as *mut u8;
    unsafe { *p = 1 };
}
