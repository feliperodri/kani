// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The escape bit's cost: a `Vec<*const u8>` holds a pointer into the caller's allocation, which
//! the body never sees, and the program has no undefined behavior; still, a pointer into that
//! allocation is in memory, so the gate stays closed (GATED).

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn f(p: *const u8) -> u8 {
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let a: u8 = kani::any();
    let _ = unsafe { f(&raw const a) };
}

fn caller_body() {
    let x = 7u8;
    let px = &raw const x;
    let mut v: Vec<*const u8> = Vec::with_capacity(1);
    v.push(px);
    let _ = unsafe { f(px) };
    assert!(v.len() == 1);
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
