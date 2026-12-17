// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A precondition that calls `kani::internal::assume_postcondition` itself, which assumes, and so
//! cuts the caller's executions with `k != 1`, where the undefined behavior after the call is:
//! GATED. A later version that lifts the gate accepts only the calls the contract macros wrote.

#[kani::requires({ kani::internal::assume_postcondition(k == 1); true })]
#[kani::footprint(rd(p))]
unsafe fn peek(p: *const u8, k: u8) -> u8 {
    unsafe { *p }
}

#[kani::proof_for_contract(peek)]
fn check_peek() {
    let a: u8 = kani::any();
    unsafe { peek(&a, kani::any()) };
}

#[kani::proof]
#[kani::stub_verified(peek)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let k: u8 = kani::any();
    let _v = unsafe { peek(px, k) };
    if k == 0 {
        unsafe { *px = 2 };
        let _w = *s;
    }
}
