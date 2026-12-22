// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z mem-predicates -Z unstable-options --cbmc-args --object-bits 12

//! The precondition cuts only part of the executions where both pointers are in the buffer: those
//! with a nonzero byte at `p0`, the only ones where the body writes through `p0`. Every placement
//! is reached, so the placement covers hold; the caller's array has the extent and holds 5s, and
//! the body is UB there. The memory predicate asks about memory past the window: GATED.

use std::ptr::slice_from_raw_parts_mut;

// Either thirty-two writable bytes at `p0`, or a zero there: in the generated harness's
// buffer, only the zero.
#[kani::requires(kani::mem::can_write(slice_from_raw_parts_mut(p0, 32)) || unsafe { *p0 == 0 })]
#[kani::footprint(rd(p0), rd(p1), wr(p0), wr(p1))]
#[kani::modifies(p0, p1)]
unsafe fn split_write(p0: *mut u8, p1: *mut u8) {
    let v = unsafe { *p0 };
    let r = unsafe { &mut *p1 };
    if v != 0 {
        unsafe { *p0 = 1 };
    }
    *r = 2;
}

#[kani::proof_for_contract(split_write)]
#[kani::pointer_harness(8)]
fn check_split_write() {
    let mut a: [u8; 32] = kani::any();
    let mut b: u8 = kani::any();
    unsafe { split_write(a.as_mut_ptr(), &raw mut b) };
}

#[kani::proof]
#[kani::stub_verified(split_write)]
fn caller() {
    let mut a = [5u8; 32];
    let p = a.as_mut_ptr();
    unsafe { split_write(p, p) };
}
