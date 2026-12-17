// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! With `p` the `Box`'s own pointer, the write through it is a foreign write to the protected `Box`
//! argument: undefined behavior at the call.

#[kani::footprint(wr(p), frees(b))]
#[kani::modifies(p)]
unsafe fn release(b: Box<u8>, p: *mut u8) {
    unsafe { *p = 1 };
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
