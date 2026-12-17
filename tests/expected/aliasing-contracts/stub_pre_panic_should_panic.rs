// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A precondition that panics, in a stub reached through a function pointer by a `should_panic`
//! caller. The footprint is right and its proof verifies, but the program evaluates no
//! precondition: the body writes through a pointer derived from a shared reference (undefined
//! behavior in Miri). The stub's gate fails where the stub starts, before the precondition, so
//! the expected panic does not make the caller verify.

fn check_small(v: u8) -> bool {
    if v > 3 {
        panic!("big");
    }
    true
}

#[kani::requires(check_small(v))]
#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn f(p: *mut u8, v: u8) {
    unsafe { *p = v };
}

#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    let v: u8 = kani::any();
    kani::assume(v <= 3);
    unsafe { f(&raw mut a, v) };
}

#[kani::proof]
#[kani::should_panic]
#[kani::stub_verified(f)]
fn caller() {
    let x: u8 = 0;
    let p = &x as *const u8 as *mut u8;
    let h: unsafe fn(*mut u8, u8) = std::hint::black_box(f);
    unsafe { h(p, 7) };
}
