// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The cost of the escape bit: pointers stored in memory before the call (in a local and in a heap
//! allocation) point into another allocation than the call's, which the function cannot reach.
//! The bit does not record where a pointer was stored, so the gate stays closed for that
//! allocation (GATED). Miri: no undefined behavior.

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
    let y = 8u8;
    let py = &raw const y;
    let cell: *const u8 = py;
    let held = &raw const cell;
    let boxed = Box::new(py);
    let _ = unsafe { f(&raw const x) };
    assert!(unsafe { **held } == 8 && unsafe { **boxed } == 8);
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
