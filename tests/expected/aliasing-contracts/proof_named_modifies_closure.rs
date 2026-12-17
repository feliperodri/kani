// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_poke --cbmc-args --object-bits 12

//! A closure of the function's body bound to `__kani_modifies_poke`, the name of a closure of its
//! contract, writes through the pointer it captured while its own protected argument is Active:
//! undefined behavior that the proof reports. The checks recognize the contract's closures by the
//! closures and bindings that the contract macros wrote, not by their names, which user code can
//! also write.

#[kani::footprint(rd(p), wr(p))]
#[kani::modifies(p)]
unsafe fn poke(p: *mut u8) {
    // A closure of the function's own code, bound to the name of a closure of its contract.
    let __kani_modifies_poke = move |r: &mut u8| {
        *r = 1;
        unsafe { *p = 5 };
    };
    __kani_modifies_poke(unsafe { &mut *p });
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
