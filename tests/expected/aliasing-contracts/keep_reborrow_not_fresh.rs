// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The control of `fail_keep_fresh_box`: the kept pointer is a new borrow of the argument, in
//! memory that existed at the call: the keep check passes.

#[kani::footprint(rd(p), returns(keep_mut(p)))]
unsafe fn reborrow(p: *mut u8) -> *mut u8 {
    let r: &mut u8 = unsafe { &mut *p };
    let _ = *r;
    r as *mut u8
}

#[kani::proof_for_contract(reborrow)]
fn check_reborrow() {
    let mut x: u8 = kani::any();
    let _ = unsafe { reborrow(&raw mut x) };
}
