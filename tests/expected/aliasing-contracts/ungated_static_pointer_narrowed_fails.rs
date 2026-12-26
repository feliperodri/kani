// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A static of pointer type that the harness sets before the call and the caller sets to
//! another value: the havoc of the statics gives it every value, pointers included, so the proof
//! reaches the body's write through `q` (outside its footprint) and fails, and the caller is
//! GATED. The body compares pointers, which exposes nothing. Miri: the caller's read through the
//! shared reference after the call is undefined behavior.

static mut P: *mut u8 = core::ptr::null_mut();

#[cfg_attr(kani, kani::footprint(rd(static P), rd(q)))]
#[cfg_attr(kani, kani::modifies(q))]
unsafe fn f(q: *mut u8) -> u8 {
    if unsafe { P } == core::ptr::without_provenance_mut(1) {
        unsafe { *q = 9 };
    }
    unsafe { *q }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    unsafe { P = core::ptr::null_mut() };
    let mut c: u8 = kani::any();
    let _ = unsafe { f(&raw mut c) };
}

fn caller_body() {
    unsafe { P = core::ptr::without_provenance_mut(1) };
    let mut y = 0u8;
    let py = &raw mut y;
    let s: &u8 = unsafe { &*py };
    let _ = unsafe { f(py) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
