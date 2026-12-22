// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A `[bool]` `modifies` target, which the stub havocs element by element (`write_any_slice`): the
//! body writes the byte 2 into the first element, which the caller reads back as a byte and, where
//! it is 2, writes through a stale `&mut`. The havoc of a `bool` never leaves the byte 2, so the
//! stub stays GATED. Miri: the write through the stale reference is undefined behavior.

#[cfg_attr(kani, kani::modifies(s))]
#[cfg_attr(kani, kani::footprint(wr(s)))]
unsafe fn g(s: *mut [bool]) {
    unsafe { (s as *mut u8).write(2) };
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(2)]
fn check_g() {
    let mut a: [bool; 2] = kani::any();
    unsafe { g(&raw mut a as *mut [bool]) };
}

fn caller_body() {
    let mut b = [false; 2];
    let mut x: u8 = 0;
    let px = &raw mut x;
    let r = unsafe { &mut *px };
    unsafe { g(&raw mut b as *mut [bool]) };
    let byte = unsafe { *((&raw const b) as *const u8) };
    if byte == 2 {
        unsafe { *px = 1 };
        *r = 2;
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
