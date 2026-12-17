// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A foreign read of a protected Reserved reference makes it conflicted, which is no undefined
//! behavior.

#[kani::footprint(rd(q))]
#[kani::requires(true)]
unsafe fn idle(_r: &mut u8, q: *const u8) -> u8 {
    unsafe { *q }
}

#[kani::proof_for_contract(idle)]
fn check_idle() {
    let mut a: u8 = kani::any();
    let p = &raw mut a;
    unsafe { idle(&mut *p, p) };
}

#[kani::proof]
#[kani::stub_verified(idle)]
fn aliased() {
    let mut x = 4u8;
    let p = &raw mut x;
    let _v = unsafe { idle(&mut *p, p) };
    let _w = x;
}
