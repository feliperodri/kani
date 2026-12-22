// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options -Z aliasing-footprints-ungated --cbmc-args --object-bits 12

//! The ungated mode's exclusion list: a `frees` item. The stub soundness proof covers one at the
//! top level, but not in a stub inside the proof of another footprint
//! (`ungated_frees_stub_in_proof`): the stub stays GATED in the ungated mode.

#[kani::footprint(frees(b))]
#[kani::modifies(p)]
unsafe fn release(b: Box<u8>, p: *mut u8) {
    drop(b)
}

#[kani::proof_for_contract(release)]
fn check_release() {
    let mut y: u8 = kani::any();
    unsafe { release(Box::new(kani::any::<u8>()), &raw mut y) };
}

#[kani::proof]
#[kani::stub_verified(release)]
fn caller() {
    let raw = Box::into_raw(Box::new(0u8));
    unsafe { release(Box::from_raw(raw), raw) };
}
