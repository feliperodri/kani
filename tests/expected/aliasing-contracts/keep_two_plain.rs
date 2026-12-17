// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_two --cbmc-args --object-bits 12

//! The same without interior mutability: a foreign access always leaves a node at or below where a
//! local one does, so the stub keeps every undefined behavior.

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
