// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_free_raw --cbmc-args --object-bits 12

//! `frees` of a raw pointer needs a value-side check that Kani's contracts do not have yet: it
//! fails as undecided.

#[kani::footprint(frees(p))]
unsafe fn free_raw(p: *mut u8) {
    drop(unsafe { Box::from_raw(p) })
}

#[kani::proof_for_contract(free_raw)]
fn check_free_raw() {
    unsafe { free_raw(Box::into_raw(Box::new(kani::any::<u8>()))) };
}
