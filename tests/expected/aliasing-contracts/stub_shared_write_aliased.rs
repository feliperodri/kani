// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness aliased_write --cbmc-args --object-bits 12

#[kani::footprint(wr(q), rd(s))]
#[kani::modifies(q)]
unsafe fn write_shared(s: &u8, q: *mut u8) -> u8 {
    unsafe { *q = 3 };
    *s
}

#[kani::proof_for_contract(write_shared)]
fn check_write_shared() {
    let a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { write_shared(&a, &raw mut b) };
}

#[kani::footprint(rd(q), rd(s))]
#[kani::requires(true)]
unsafe fn read_shared(s: &u8, q: *const u8) -> u8 {
    let v = unsafe { *q };
    v.wrapping_add(*s)
}

#[kani::proof_for_contract(read_shared)]
fn check_read_shared() {
    let a: u8 = kani::any();
    let p = &a as *const u8;
    unsafe { read_shared(&*p, p) };
}

#[kani::proof]
#[kani::stub_verified(write_shared)]
fn aliased_write() {
    let mut x = 4u8;
    let p = &raw mut x;
    let _v = unsafe { write_shared(&*p, p) };
}
