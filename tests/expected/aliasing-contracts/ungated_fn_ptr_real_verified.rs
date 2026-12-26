// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of the escape bit's function pointer channel: a real function pointer, stored in
//! memory before the call, points into a function, which no place accesses. The escape bit skips
//! it, and the caller verifies. (A function pointer passed to the call keeps the stub gated:
//! `ungated_fn_ptr_arg_unused_stays_gated`.) Miri: no undefined behavior.

fn dummy() {}

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn f(p: *mut u8) -> u8 {
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let _ = unsafe { f(&raw mut a) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let mut cell: fn() = dummy;
    let pc = &raw mut cell;
    unsafe { *pc = dummy };
    let _ = unsafe { f(px) };
    let _v = *s;
    let _h = unsafe { *pc };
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
