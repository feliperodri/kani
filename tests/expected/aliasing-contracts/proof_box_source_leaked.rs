// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The control of `proof_box_source`: the call leaks the `Box`, so the harness does not access its
//! memory after the call, and the proof verifies.

#[kani::footprint(wr(b))]
#[kani::modifies(&*b)]
fn set_box(mut b: Box<u8>) -> *mut u8 {
    *b = 3;
    Box::into_raw(b)
}

#[kani::proof_for_contract(set_box)]
fn check_set_box() {
    let b = Box::new(kani::any::<u8>());
    let _ = set_box(b);
}
