// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The proof replaces a function that writes with `#[kani::stub]`, so it proves the read footprint
//! of a program that does not write. The stub's check that its proof replaced no function (the
//! proof trusted the replacement's accesses) fails in the ungated mode too.

fn touch(p: *mut u8) {
    unsafe { *p = 5 };
}

fn touch_model(_p: *mut u8) {}

#[kani::footprint(rd(p))]
#[kani::modifies(p)]
unsafe fn peek_after(p: *mut u8) -> u8 {
    touch(p);
    unsafe { *p }
}

#[kani::proof_for_contract(peek_after)]
#[kani::stub(touch, touch_model)]
fn check_peek_after() {
    let mut a: u8 = kani::any();
    let _ = unsafe { peek_after(&raw mut a) };
}

#[kani::proof]
#[kani::stub_verified(peek_after)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let _v = unsafe { peek_after(px) };
    let _w = *s;
}
