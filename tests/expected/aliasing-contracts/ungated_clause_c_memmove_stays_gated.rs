// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! As `ungated_clause_c_memset_stays_gated`, with the C library's `memmove` (GATED). Miri: the
//! write through `r1` after `r2` is undefined behavior. The clause effect check reports the call of
//! the foreign function in both harnesses too.

use std::ffi::c_void;

extern "C" {
    fn memmove(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void;
}

#[cfg_attr(kani, kani::footprint(rd(p)))]
#[cfg_attr(kani, kani::requires({
    let z = 0u8;
    unsafe { memmove(p as *mut c_void, &raw const z as *const c_void, 1) };
    true
}))]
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
