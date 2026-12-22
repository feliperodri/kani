// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options -Z aliasing-footprints-ungated --cbmc-args --object-bits 12

//! The ungated mode's exclusion list: a `same(ret...)` keep, which the stub soundness proof does
//! not have (no keep copies another keep's tag).

#[kani::footprint(rd(p), returns(ret.0 = keep_mut(p)), returns(ret.1 = same(ret.0)))]
#[kani::ensures(|r: &(*mut u8, *mut u8)| r.0 == p && r.1 == p)]
unsafe fn twice(p: *mut u8) -> (*mut u8, *mut u8) {
    let k: &mut u8 = unsafe { &mut *p };
    let raw = k as *mut u8;
    (k as *mut u8, raw)
}

#[kani::proof_for_contract(twice)]
fn check_twice() {
    let mut x: u8 = kani::any();
    let _ = unsafe { twice(&raw mut x) };
}

#[kani::proof]
#[kani::stub_verified(twice)]
fn caller() {
    let mut x = 0u8;
    let p = &raw mut x;
    let (k, raw) = unsafe { twice(p) };
    unsafe { *k = 2 };
    unsafe { *raw = 1 };
}
