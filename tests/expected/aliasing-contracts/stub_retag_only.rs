// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness write_after_touch --cbmc-args --object-bits 12

//! Creating a shared reborrow reads through its source: its footprint is a read, which freezes the
//! caller's Active `a`.

#[kani::footprint(rd(p))]
#[kani::requires(true)]
unsafe fn touch(p: *const u8) {
    let _r: &u8 = unsafe { &*p };
}

#[kani::proof_for_contract(touch)]
fn check_touch() {
    let x: u8 = kani::any();
    unsafe { touch(&x as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(touch)]
fn write_after_touch() {
    let mut x = 0u8;
    let p = &raw mut x;
    let a = unsafe { &mut *p };
    *a = 1;
    unsafe { touch(p) };
    *a = 2;
}
