// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_poke --cbmc-args --object-bits 12

//! The control of `proof_named_check_closure`: the same closure under another name.

#[kani::footprint(rd(p), wr(p))]
#[kani::modifies(p)]
unsafe fn poke(p: *mut u8) {
    // A closure of the function's own code, bound to the name of a closure of its contract.
    let body_closure = move |r: &mut u8| {
        *r = 1;
        unsafe { *p = 5 };
    };
    body_closure(unsafe { &mut *p });
}

#[kani::proof_for_contract(poke)]
fn check_poke() {
    let mut x: u8 = kani::any();
    unsafe { poke(&raw mut x) };
}

#[kani::proof]
fn plain_call() {
    let mut x: u8 = 0;
    unsafe { poke(&raw mut x) };
}
