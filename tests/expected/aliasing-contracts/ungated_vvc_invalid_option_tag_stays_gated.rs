// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options -Z valid-value-checks --cbmc-args --object-bits 12

//! With valid-value checks, the body writes an invalid tag into an `Option<u8>` target, which the
//! caller then reads. The stub's havoc produces only valid `Option<u8>` values, and the stub stays
//! GATED. Miri: the read of the invalid `Option<u8>` is undefined behavior.

#[cfg_attr(kani, kani::modifies(slot))]
#[cfg_attr(kani, kani::footprint(wr(slot)))]
unsafe fn g(slot: *mut Option<u8>) {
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
    let mut b: Option<u8> = None;
    unsafe { g(&raw mut b) };
    let c = b;
    if c.is_some() {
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
