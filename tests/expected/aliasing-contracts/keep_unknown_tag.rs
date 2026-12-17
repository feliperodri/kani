// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_load --cbmc-args --object-bits 12

//! The returned pointer was loaded from memory that existed when the function was called, whose
//! tags the proof forgets: its tag is unknown, which the end check cannot relate to the footprint.

#[kani::footprint(rd(pp), returns(keep_mut(pp)))]
unsafe fn load(pp: *mut *mut u8) -> *mut u8 {
    unsafe { *pp }
}

#[kani::proof_for_contract(load)]
fn check_load() {
    let mut x: u8 = kani::any();
    let mut p = &raw mut x;
    let _ = unsafe { load(&raw mut p) };
}
