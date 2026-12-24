// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A precondition that writes the caller's byte through the C library's `memset`, which only Kani's
//! run executes. The clause walk counts a call of a foreign function as an effect (GATED). Miri:
//! the real program never runs the clause, so `x` keeps its value, and the write through `r1` after
//! `r2` is undefined behavior. The clause effect check reports the call of the foreign function in
//! both harnesses too.

use std::ffi::c_void;

extern "C" {
    fn memset(s: *mut c_void, c: i32, n: usize) -> *mut c_void;
}

#[cfg_attr(kani, kani::footprint(rd(p)))]
#[cfg_attr(kani, kani::requires({ unsafe { memset(p as *mut c_void, 0, 1) }; true }))]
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

fn caller_body(v: u8) {
    let mut x = v;
    let px = &raw mut x;
    let _ = unsafe { f(px) };
    if x != 0 {
        let r1 = unsafe { &mut *px };
        let r2 = unsafe { &mut *px };
        *r2 = 1;
        *r1 = 2;
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body(kani::any())
}

fn main() {
    caller_body(1)
}
