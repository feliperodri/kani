// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! With one pointer as both arguments, the write through `p0` disables the body's reborrow of `p1`,
//! so the body is undefined behavior; its proof on separate allocations never sees it, and the
//! stub's events alone (through one tag) are not. The stub counts the two arguments as two
//! sources, although they have one tag, and fails closed.

#[kani::footprint(rd(p1), wr(p0), wr(p1))]
#[kani::modifies(p0, p1)]
unsafe fn cross(p0: *mut u8, p1: *mut u8) {
    let b = unsafe { &mut *p1 };
    unsafe { *p0 = 1 };
    *b = 2;
}

#[kani::proof_for_contract(cross)]
fn check_cross() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { cross(&raw mut a, &raw mut b) };
}

#[kani::proof]
#[kani::stub_verified(cross)]
fn same_pointer() {
    let mut x = 0u8;
    let p = &raw mut x;
    unsafe { cross(p, p) };
}
