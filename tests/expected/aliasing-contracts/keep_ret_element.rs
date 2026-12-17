// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_first --cbmc-args --object-bits 12

//! A reborrow of the first element: its creation reads that element (`rd(p[0..1])`).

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
