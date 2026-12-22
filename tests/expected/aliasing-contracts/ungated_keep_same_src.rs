// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options -Z aliasing-footprints-ungated --cbmc-args --object-bits 12

//! The ungated mode's exclusion list: a `same(src)` keep, which the stub soundness proof does not
//! have (its keeps are new borrows).

#[kani::footprint(returns(same(p)))]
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
