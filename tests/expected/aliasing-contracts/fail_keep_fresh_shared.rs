// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! `fail_keep_fresh_box` with a shared reborrow of the leaked `Box` kept: it failed the keep check
//! before, and fails as a keep of fresh memory now.

#[kani::footprint(rd(p), returns(keep_mut(p)))]
fn copy_to_leak(p: *const u8) -> *mut u8 {
    let b: &'static mut u8 = Box::leak(Box::new(unsafe { *p }));
    let r: &u8 = &*b;
    r as *const u8 as *mut u8
}

#[kani::proof_for_contract(copy_to_leak)]
fn check_copy_to_leak() {
    let x: u8 = kani::any();
    let _ = copy_to_leak(&raw const x);
}
