// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! A precondition that forgets a bracket of its own, which would leave the checks off after the
//! clause, in the caller that runs the contract: the user's call of the bracket fails as undecided
//! inside a clause too, in every mode.

#[kani::requires({ core::mem::forget(kani::internal::enter_contract_clause_guard()); true })]
#[kani::footprint(rd(p))]
unsafe fn peek(p: *const u8) -> u8 {
    unsafe { *p }
}

#[kani::proof_for_contract(peek)]
fn check_peek() {
    let a: u8 = kani::any();
    unsafe { peek(&a) };
}

#[kani::proof]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let _v = unsafe { peek(px) };
    unsafe { *px = 2 };
    let _w = *s;
}
