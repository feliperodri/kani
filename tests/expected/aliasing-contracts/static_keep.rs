// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_handle --cbmc-args --object-bits 12

//! The function returns a reborrow of a static: a keep whose source is the static's root.

static mut H: u8 = 0;

#[kani::footprint(rd(static H), returns(keep_mut(static H)))]
#[kani::ensures(|k: &*mut u8| *k == &raw mut H)]
fn handle() -> *mut u8 {
    unsafe { &mut *(&raw mut H) as *mut u8 }
}

#[kani::proof_for_contract(handle)]
fn check_handle() {
    let _ = handle();
}
