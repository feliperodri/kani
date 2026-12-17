// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! A stub forgets its by-value arguments: one whose body forgets its `Box` does not free it, so the
//! caller may still use it.

#[kani::footprint(rd(b))]
fn keep_alive(b: Box<u8>) {
    core::mem::forget(b)
}

#[kani::proof_for_contract(keep_alive)]
fn check_keep_alive() {
    keep_alive(Box::new(kani::any()));
}

#[kani::proof]
#[kani::stub_verified(keep_alive)]
fn caller() {
    let raw = Box::into_raw(Box::new(0u8));
    keep_alive(unsafe { Box::from_raw(raw) });
    unsafe { *raw = 1 };
    unsafe { drop(Box::from_raw(raw)) };
}
