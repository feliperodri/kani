// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of the havoc channel: two stubs in a row, the first one writing a byte. A byte cannot
//! hold a pointer, so the havoc keeps no escape bit, and the caller verifies. Miri: no undefined
//! behavior.

#[cfg_attr(kani, kani::footprint(wr(p)))]
#[cfg_attr(kani, kani::modifies(p))]
unsafe fn g(p: *mut u8) {
    unsafe { *p = 1 };
}

#[cfg_attr(kani, kani::footprint(rd(q)))]
unsafe fn f(q: *const u8) -> u8 {
    unsafe { *q }
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(1)]
fn check_g() {
    let mut a: u8 = kani::any();
    unsafe { g(&raw mut a) };
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let a: u8 = kani::any();
    let _ = unsafe { f(&raw const a) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    unsafe { g(px) };
    let _ = unsafe { f(px) };
    let s: &u8 = &x;
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(g)]
#[kani::stub_verified(f)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
