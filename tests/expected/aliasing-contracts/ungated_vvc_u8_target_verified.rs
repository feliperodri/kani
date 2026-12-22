// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options -Z valid-value-checks --cbmc-args --object-bits 12

//! Control: with valid-value checks, a `u8` target, whose every byte pattern is a valid value: the
//! stub's havoc can produce whatever the body writes there, and the stub's gate passes
//! (VERIFIED). Miri: no undefined behavior.

#[cfg_attr(kani, kani::modifies(slot))]
#[cfg_attr(kani, kani::footprint(wr(slot)))]
unsafe fn g(slot: *mut u8) {
    unsafe { slot.write(2) };
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(1)]
fn check_g() {
    let mut a = kani::any();
    unsafe { g(&raw mut a) };
}

fn caller_body() {
    let mut b = 0u8;
    unsafe { g(&raw mut b) };
    let c = b;
    if c == 2 {
        let _ = 1;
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
