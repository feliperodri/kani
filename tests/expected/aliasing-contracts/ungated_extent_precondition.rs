// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z mem-predicates -Z unstable-options --cbmc-args --object-bits 12

//! The precondition asks for more bytes at `p0` than the generated harness's buffer has, so the
//! generated proof never runs `p0` in the buffer: it verifies, with no execution where the two
//! pointers share an allocation. The caller passes one pointer twice, a placement inside the
//! window, where the body's write through `p0` disables the reborrow of `p1`. The precondition's
//! memory predicate asks about memory past the window, and no placement with `p0` in the buffer is
//! reached: GATED.

use std::ptr::slice_from_raw_parts_mut;

// Thirty-two writable bytes at `p0`: more than the buffer of the generated harness has.
#[kani::requires(kani::mem::can_write(slice_from_raw_parts_mut(p0, 32)))]
#[kani::footprint(rd(p1), wr(p0), wr(p1))]
#[kani::modifies(p0, p1)]
unsafe fn split_write(p0: *mut u8, p1: *mut u8) {
    let r = unsafe { &mut *p1 };
    unsafe { *p0 = 1 };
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
    let mut a = [0u8; 32];
    let p = a.as_mut_ptr();
    unsafe { split_write(p, p) };
}
