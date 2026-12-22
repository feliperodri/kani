// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A footprint stub's `modifies` havoc gives the `bool` target a valid value, but the body writes
//! the byte 2 there through a `*mut u8`, which is no undefined behavior. The caller reads the byte
//! back through a `*const u8` (no undefined behavior either) and, where it is 2, uses a shared
//! reference that a write disabled. The havoc cannot leave the byte 2, so the stub stays GATED:
//! a `modifies` target's havoc counts only for a type whose every byte pattern is valid, in every
//! mode. Miri: the read through the disabled reference is undefined behavior.

#[cfg_attr(kani, kani::footprint(wr(slot)))]
#[cfg_attr(kani, kani::modifies(slot))]
unsafe fn g(slot: *mut bool) {
    unsafe { (slot as *mut u8).write(2) };
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(1)]
fn check_g() {
    let mut a: bool = kani::any();
    unsafe { g(&raw mut a) };
}

fn caller_body() {
    let mut b = false;
    let p = &raw mut b;
    let mut y = 0u8;
    let yp = &raw mut y;
    let yr = unsafe { &*yp };
    unsafe { g(p) };
    let byte = unsafe { *(p as *const u8) };
    if byte == 2 {
        unsafe { *yp = 1 };
        let _v = *yr;
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(g)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
