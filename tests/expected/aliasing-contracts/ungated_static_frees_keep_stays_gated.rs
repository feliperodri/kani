// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The three classes in one footprint, a static source, a `frees` item and a keep: no theorem
//! covers them together, so the stub keeps its gate, with the combination named. The proof
//! verifies; the caller fails on the gate. Miri: no undefined behavior.

static mut N: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(static N), rd(p), frees(b), returns(keep_mut(p))))]
#[cfg_attr(kani, kani::ensures(|q: &*mut u8| *q == p))]
unsafe fn f(p: *mut u8, b: Box<u8>) -> *mut u8 {
    let _n = unsafe { N };
    drop(b);
    let k: &mut u8 = unsafe { &mut *p };
    k as *mut u8
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut x: u8 = kani::any();
    let _ = unsafe { f(&raw mut x, Box::new(kani::any())) };
}

fn caller_body() {
    let mut x = 0u8;
    let p = &raw mut x;
    let q = unsafe { f(p, Box::new(7)) };
    unsafe { *q = 2 };
    unsafe { *p = 1 };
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
