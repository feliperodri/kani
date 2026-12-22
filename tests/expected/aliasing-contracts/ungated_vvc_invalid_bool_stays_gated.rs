// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options -Z valid-value-checks --cbmc-args --object-bits 12

//! With valid-value checks, the body writes the byte 2 into a `bool` target through a cast
//! pointer, which the caller then reads: undefined behavior that the checks report. The stub's
//! havoc of its `modifies` target produces only valid `bool`s, so it cannot stand for the body's
//! output, and the stub stays GATED (a target whose every byte pattern is not a valid value).
//! Miri: the read of the invalid `bool` is undefined behavior.

#[cfg_attr(kani, kani::modifies(slot))]
#[cfg_attr(kani, kani::footprint(wr(slot)))]
unsafe fn g(slot: *mut bool) {
    unsafe { (slot as *mut u8).write(2) };
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(1)]
fn check_g() {
    let mut a = kani::any();
    unsafe { g(&raw mut a) };
}

fn caller_body() {
    let mut b = false;
    unsafe { g(&raw mut b) };
    let c = b;
    if c {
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
