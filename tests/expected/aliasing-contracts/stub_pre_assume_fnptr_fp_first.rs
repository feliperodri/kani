// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! `stub_pre_assume_fnptr` with the footprint above the precondition: the attributes expand
//! top-down, and the stub still starts before the precondition, so its gate fails there, through a
//! direct call and through a function pointer. The proof `check_f` fails closed, and the proof
//! `check_g` of the value contract fails as vacuous.

#[kani::footprint(rd(p))]
#[kani::requires({ kani::assume(false); true })]
unsafe fn f(p: *mut u8) {
    unsafe { *p = 1 };
}

#[kani::requires({ kani::assume(false); true })]
unsafe fn g(p: *mut u8) {
    unsafe { *p = 1 };
}

#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    unsafe { f(&raw mut a) };
}

#[kani::proof_for_contract(g)]
fn check_g() {
    let mut a: u8 = kani::any();
    unsafe { g(&raw mut a) };
}

#[kani::proof]
#[kani::stub_verified(f)]
fn direct() {
    let x: u8 = 0;
    let p = &x as *const u8 as *mut u8;
    unsafe { f(p) };
}

#[kani::proof]
#[kani::stub_verified(f)]
fn fnptr() {
    let x: u8 = 0;
    let p = &x as *const u8 as *mut u8;
    let h: unsafe fn(*mut u8) = std::hint::black_box(f);
    unsafe { h(p) };
}

#[kani::proof]
#[kani::stub_verified(g)]
fn plain_fnptr() {
    let x: u8 = 0;
    let p = &x as *const u8 as *mut u8;
    let h: unsafe fn(*mut u8) = std::hint::black_box(g);
    unsafe { h(p) };
}
