// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A precondition that assumes `false` cuts every execution that reaches the stub. The stub starts
//! before its preconditions, on every path into it, so its gate fails there: through a direct call,
//! and through a function pointer, which has no covers at the call site. The body writes through a
//! pointer derived from a shared reference (undefined behavior in Miri). The control `plain_fnptr`
//! is a value contract with the same precondition: its replaced call is unsupported. The proof
//! `check_f` fails closed: the precondition cuts every execution of the check, which then checks
//! no footprint. The proof `check_g` of the value contract fails as vacuous for the same reason.

#[kani::requires({ kani::assume(false); true })]
#[kani::footprint(rd(p))]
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
