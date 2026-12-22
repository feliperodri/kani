// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the harness's own call is undefined behavior in its state: it passes a
//! pointer whose reference a later reborrow disabled. The proof used to assume the footprint's
//! accesses allowed in every state, the harness's included; in the execution where the havoc chose
//! the harness's own state, they are now checked.

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn store(p: *mut u8) {
    unsafe { *p = 1 };
}

#[kani::proof_for_contract(store)]
fn check_store() {
    let mut x: u8 = 0;
    let first = &mut x;
    let p = first as *mut u8;
    let second = &mut x;
    *second = 5;
    unsafe { store(p) };
}
