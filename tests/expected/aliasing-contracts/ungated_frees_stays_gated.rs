// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options -Z aliasing-footprints-ungated --cbmc-args --object-bits 12

//! A `frees` item, off the ungated mode's exclusion list. This caller passes the
//! `Box` and a raw pointer into the same allocation, a placement the proof (whose harness is not
//! the generated pointer harness) did not run: the stub's gate keeps the caller GATED
//! (`ungated_frees_verified` and `ungated_frees_use_after_free_ub` have a generated harness and a placement
//! it covers; a `frees` stub inside the proof of another footprint never passes its gate,
//! `ungated_frees_stub_in_proof`).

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
