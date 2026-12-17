// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A proved body that frees memory that existed at its call, with no `frees` item, fails closed.

#[kani::footprint(rd(p), wr(p))]
#[kani::requires(true)]
unsafe fn free(p: *mut u8) {
    drop(unsafe { Box::from_raw(p) });
}

#[kani::proof_for_contract(free)]
fn check_free() {
    let b = Box::new(kani::any::<u8>());
    unsafe { free(Box::into_raw(b)) };
}
