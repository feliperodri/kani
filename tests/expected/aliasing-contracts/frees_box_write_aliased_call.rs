// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_release --cbmc-args --object-bits 12

//! `frees_box_write` with the harness passing the `Box`'s own pointer as `p`, where the write
//! through it is undefined behavior (a foreign write to the protected `Box` argument;
//! `frees_box_write_stub` has the Miri program): the proof checks the footprint's accesses against
//! the harness's own state and reports it.

#[kani::footprint(wr(p), frees(b))]
#[kani::modifies(p)]
unsafe fn release(b: Box<u8>, p: *mut u8) {
    unsafe { *p = 1 };
    drop(b)
}

#[kani::proof_for_contract(release)]
fn check_release() {
    let raw = Box::into_raw(Box::new(kani::any::<u8>()));
    unsafe { release(Box::from_raw(raw), raw) };
}

#[kani::proof]
#[kani::stub_verified(release)]
fn caller() {
    let raw = Box::into_raw(Box::new(0u8));
    unsafe { release(Box::from_raw(raw), raw) };
}
