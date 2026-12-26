// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A `stores` keep out of the gate: the body stores a new borrow of `p` in the place `*out`, which
//! starts null. The stub passes its gate (its havoc of the place is its own) and the caller, which
//! writes through the stored pointer and then through `p`, verifies. Miri: no undefined behavior.

#[cfg_attr(kani, kani::footprint(rd(p), wr(out), stores((*out) = keep_mut(p))))]
#[cfg_attr(kani, kani::modifies(out))]
#[cfg_attr(kani, kani::ensures(|_r: &()| *out == p))]
unsafe fn f(p: *mut u8, out: &mut *mut u8) {
    let k: &mut u8 = unsafe { &mut *p };
    *out = k as *mut u8;
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut x: u8 = kani::any();
    let mut o: *mut u8 = std::ptr::null_mut();
    unsafe { f(&raw mut x, &mut o) };
}

fn caller_body() {
    let mut x = 0u8;
    let p = &raw mut x;
    let mut o: *mut u8 = std::ptr::null_mut();
    unsafe { f(p, &mut o) };
    unsafe { *o = 2 };
    unsafe { *p = 3 };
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
