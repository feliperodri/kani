// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A generic `modifies` target, instantiated with `bool`: the rule runs on the instance, whose
//! target type is `bool`, and the stub stays GATED; the body writes the byte 2, which the caller
//! reads back as a byte and, where it is 2, writes through a stale `&mut`. Miri: the write through
//! the stale reference is undefined behavior.

#[cfg_attr(kani, kani::modifies(slot))]
#[cfg_attr(kani, kani::footprint(wr(slot)))]
unsafe fn g<T>(slot: *mut T) {
    unsafe { (slot as *mut u8).write(2) };
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(1)]
fn check_g() {
    let mut a: bool = kani::any();
    unsafe { g::<bool>(&raw mut a) };
}

fn caller_body() {
    let mut b = false;
    let mut x: u8 = 0;
    let px = &raw mut x;
    let r = unsafe { &mut *px };
    unsafe { g::<bool>(&raw mut b) };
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
