// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! Writing through the element, then through the array at the other element: fine.

#[kani::footprint(rd(p[0..1]), returns(keep_mut(p)))]
#[kani::ensures(|e: &*mut u8| *e == p as *mut u8)]
unsafe fn first(p: *mut [u8; 2]) -> *mut u8 {
    unsafe { &mut (*p)[0] as *mut u8 }
}

#[kani::proof_for_contract(first)]
fn check_first() {
    let mut x: [u8; 2] = kani::any();
    let _ = unsafe { first(&raw mut x) };
}

#[kani::proof]
#[kani::stub_verified(first)]
fn caller() {
    let mut x = [0u8; 2];
    let p = &raw mut x;
    let e = unsafe { first(p) };
    unsafe { *e = 5 };
    unsafe { (*p)[1] = 1 };
}
