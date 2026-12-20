// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A body with undefined behavior at the trailing padding of a struct whose tail is a slice of
//! cells: it makes a shared reference over its argument's memory, writes the padding after the
//! slice's last element through the argument, and reborrows. The padding is frozen, so the reborrow
//! reads it through the disabled tag (Miri, Tree Borrows: UB in the body at offset 7). The proof
//! finds it and fails, and the caller is GATED.
use std::cell::Cell;

#[repr(C)]
struct H {
    len: u32,
    data: [Cell<u8>],
}

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn body(p: *mut [u32; 2]) {
    let b = p as *mut u8;
    let h: &H = unsafe { &*(std::ptr::slice_from_raw_parts_mut(b, 3) as *const H) };
    unsafe { *b.add(7) = 1 };
    let h2: &H = &*h;
    std::hint::black_box(h2.len);
}

#[kani::proof_for_contract(body)]
#[kani::pointer_harness(8)]
fn check_body() {
    let mut a: [u32; 2] = kani::any();
    unsafe { body(&raw mut a) };
}

#[kani::proof]
#[kani::stub_verified(body)]
fn caller() {
    let mut a = [0u32; 2];
    unsafe { body(&raw mut a) };
}
