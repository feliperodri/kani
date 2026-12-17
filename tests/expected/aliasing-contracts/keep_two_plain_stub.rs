// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! The write through `k1` disables its sibling `k2`: undefined behavior at the write through `k2`,
//! in the body and in the stub.

#[kani::footprint(rd(v), rd(v), rd(v), returns(ret.0 = keep_mut(v)), returns(ret.1 = keep_mut(v)))]
#[kani::ensures(|r: &(*mut u8, *mut u8)| r.0 == v && r.1 == v)]
unsafe fn two(v: *mut u8) -> (*mut u8, *mut u8) {
    let m = unsafe { &mut *v };
    let k1 = unsafe { &mut *(m as *mut u8) };
    let k2 = unsafe { &mut *(m as *mut u8) };
    (k1 as *mut u8, k2 as *mut u8)
}

#[kani::proof_for_contract(two)]
fn check_two() {
    let mut c: u8 = kani::any();
    let _ = unsafe { two(&raw mut c) };
}

#[kani::proof]
#[kani::stub_verified(two)]
fn caller() {
    let mut c = 0u8;
    let v = &raw mut c;
    let (k1, k2) = unsafe { two(v) };
    unsafe { *k1 = 1 };
    let _r = unsafe { *v };
    unsafe { *k2 = 2 };
}
