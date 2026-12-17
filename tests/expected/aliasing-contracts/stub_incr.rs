// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

#[kani::footprint(rd(y), wr(y))]
#[kani::modifies(y)]
fn incr(y: &mut u8) {
    *y = y.wrapping_add(1);
}

#[kani::proof_for_contract(incr)]
fn check_incr() {
    let mut a: u8 = kani::any();
    incr(&mut a);
}

#[kani::proof]
#[kani::stub_verified(incr)]
fn incr_twice() {
    let mut x = 0u8;
    let p = &raw mut x;
    incr(unsafe { &mut *p });
    incr(unsafe { &mut *p });
    let _v = unsafe { *p };
}
