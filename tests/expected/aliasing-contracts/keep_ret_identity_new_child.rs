// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_id --cbmc-args --object-bits 12

//! `keep_mut(p)` is proved too: a keep may declare a pointer below its source that the body does
//! not create (the bits agree for every slot the caller filled).

#[kani::footprint(returns(keep_mut(p)))]
#[kani::ensures(|q: &*mut u8| *q == p)]
fn id(p: *mut u8) -> *mut u8 {
    p
}

#[kani::proof_for_contract(id)]
fn check_id() {
    let mut x: u8 = kani::any();
    let _ = id(&raw mut x);
}

#[kani::proof]
#[kani::stub_verified(id)]
fn caller() {
    let mut x = 0u8;
    let p = &raw mut x;
    let q = id(p);
    unsafe { *p = 1 };
    unsafe { *q = 2 };
}
