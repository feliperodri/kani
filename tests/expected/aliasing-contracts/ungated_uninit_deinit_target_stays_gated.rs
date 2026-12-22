// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options -Z uninit-checks --cbmc-args --object-bits 12

//! With initialization checks, the body leaves its `u8` target uninitialized, which the caller
//! then reads. No havoc produces uninitialized bytes, so the stub stays GATED. Miri: the read of
//! the uninitialized `u8` is undefined behavior.

use std::mem::MaybeUninit;

#[cfg_attr(kani, kani::modifies(slot))]
#[cfg_attr(kani, kani::footprint(wr(slot)))]
unsafe fn g(slot: *mut u8) {
    unsafe { (slot as *mut MaybeUninit<u8>).write(MaybeUninit::uninit()) };
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(1)]
fn check_g() {
    let mut a = kani::any();
    unsafe { g(&raw mut a) };
}

fn caller_body() {
    let mut x: u8 = 1;
    unsafe { g(&raw mut x) };
    let v = x;
    let _ = v;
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
