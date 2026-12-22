// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of the gate's check of globals: pointers into a local and into a heap allocation
//! are not into a global, and the callers verify.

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

fn local_body() {
    let x: u8 = 3;
    let _ = unsafe { f(&raw const x) };
}

fn heap_body() {
    let b = Box::new(4u8);
    let _ = unsafe { f(&*b) };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller_local() {
    local_body()
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller_heap() {
    heap_body()
}

fn main() {
    local_body();
    heap_body();
}
