// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A precondition that assumes `false`, in the stub of a generic function's instance reached
//! through a function pointer. The body writes through a pointer derived from a shared reference
//! (undefined behavior in Miri). The stub's gate fails where it starts, before the precondition.
//! The proof fails closed: the precondition cuts every execution of the check, which then checks
//! no footprint.

#[kani::requires({ kani::assume(false); true })]
#[kani::footprint(rd(p))]
unsafe fn f<T: Copy>(p: *mut T, v: T) {
    unsafe { *p = v };
}

#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    unsafe { f(&raw mut a, 1u8) };
}

fn fnptr_body() {
    let x: u8 = 0;
    let p = &x as *const u8 as *mut u8;
    let h: unsafe fn(*mut u8, u8) = std::hint::black_box(f::<u8>);
    unsafe { h(p, 1) };
}

#[kani::proof]
#[kani::stub_verified(f)]
fn fnptr() {
    fnptr_body()
}
