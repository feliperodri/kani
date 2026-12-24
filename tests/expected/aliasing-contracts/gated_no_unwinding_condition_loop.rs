// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --no-unwinding-checks --default-unwind 2 --cbmc-args --object-bits 12

//! Today's behavior of a footprint proof outside the ungated mode: with `--no-unwinding-checks`,
//! the proof is checked only up to the unwind bound. The footprint's condition runs a loop (no
//! contract) of 1000 iterations where `*p != 0`, which the bound cuts, as it cuts the executions in
//! which the body has undefined behavior (Miri: UB in `main`, which passes `*p == 5`), so the proof
//! verifies, and CBMC warns that the result is only sound with unwinding assertions. Its stubs stay
//! gated outside the ungated mode.

#![allow(unused)]

#[cfg_attr(kani, kani::footprint(if { let mut i = 0u32; while unsafe { *p } != 0 && i < 1000 { i += 1 }; true } { wr(p), wr(q) } else { wr(p), wr(q) }))]
#[cfg_attr(kani, kani::modifies(q))]
unsafe fn f(p: *mut u8, q: *mut u8) {
    if unsafe { *p } != 0 {
        let x = unsafe { &mut *q };
        unsafe { *q = 1 };
        *x = 2;
    }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { f(&raw mut a, &raw mut b) };
}

fn main() {
    let mut a = 5u8;
    let mut b = 0u8;
    unsafe { f(&raw mut a, &raw mut b) };
}
