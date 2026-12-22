// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The same with a raw pointer result, which the stub generates as any pointer: no execution is
//! cut, and the undefined behavior after the call is reported.

#[kani::footprint()]
#[kani::ensures(|r: &*mut u8| !c || *r == p)]
fn wrap(p: *mut u8, c: bool) -> *mut u8 {
    p
}

#[kani::proof_for_contract(wrap)]
fn check_wrap() {
    let mut a: u8 = kani::any();
    let _ = wrap(&raw mut a, kani::any());
}

#[kani::proof]
#[kani::stub_verified(wrap)]
fn caller() {
    let c: bool = kani::any();
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let _w = wrap(px, c);
    if c {
        unsafe { *px = 1 };
        let _v = *s;
    }
}
