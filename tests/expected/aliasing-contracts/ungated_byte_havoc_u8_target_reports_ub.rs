// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! Control: the same body and caller with a `u8` target, whose every byte pattern is a valid value:
//! the stub's havoc can leave the byte 2, so the stub's gate passes and the checks report the
//! caller's use of the disabled reference on that path. Miri: the read through the disabled
//! reference is undefined behavior.

#[cfg_attr(kani, kani::footprint(wr(slot)))]
#[cfg_attr(kani, kani::modifies(slot))]
unsafe fn g(slot: *mut u8) {
    unsafe { slot.write(2) };
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(1)]
fn check_g() {
    let mut a: u8 = kani::any();
    unsafe { g(&raw mut a) };
}

fn caller_body() {
    let mut b = 0u8;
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
