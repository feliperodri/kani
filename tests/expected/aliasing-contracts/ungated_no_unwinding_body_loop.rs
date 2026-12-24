// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --no-unwinding-checks --default-unwind 2 --cbmc-args --object-bits 12

//! With `--no-unwinding-checks`, the unwind bound of the footprint proof cuts the executions in
//! which the body's loop (no contract) runs past it: those where `*p != 0`, in which the body has
//! undefined behavior (it writes through `q` while a reference derived from `q` is live, as Miri
//! reports for `main`). The proof verifies; the ungated mode counts no footprint proof from such a
//! run, and its caller, which passes `*p == 5`, is GATED with a line that names the flag.

#![allow(unused)]
#[cfg_attr(kani, kani::footprint(wr(p), wr(q)))]
#[cfg_attr(kani, kani::modifies(q))]
unsafe fn f(p: *mut u8, q: *mut u8) {
    let mut i = 0u32;
    while unsafe { *p } != 0 && i < 1000 {
        i += 1;
    }
    if unsafe { *p } != 0 {
        let x = unsafe { &mut *q };
        unsafe { *q = 1 };
        *x = 2;
    }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { f(&raw mut a, &raw mut b) };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let mut a: u8 = 5;
    let mut b: u8 = 0;
    unsafe { f(&raw mut a, &raw mut b) };
}

fn main() {
    let mut a = 5u8;
    let mut b = 0u8;
    unsafe { f(&raw mut a, &raw mut b) };
}
