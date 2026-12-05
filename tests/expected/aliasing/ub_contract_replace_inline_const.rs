// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts -Z stubbing

//! `peek` reads through its raw pointer argument with a closure that it builds in an inline
//! `const` block. The caller passes the parent of its Active reborrow `a`, so the read freezes
//! `a`, and the caller's next write through `a` is UB. The closure in the anonymous constant must
//! not hide the contract's replacement closure: replacing the call by the contract must not verify.

#[kani::requires(true)]
#[kani::ensures(|_: &u8| true)]
unsafe fn peek(p: *const u8) -> u8 {
    let read = const { |q: *const u8| unsafe { *q } };
    read(p)
}

fn caller() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let a = unsafe { &mut *p };
    *a = 1;
    let _v = unsafe { peek(p) };
    *a = 2;
}

#[kani::proof_for_contract(peek)]
fn check_peek() {
    let x: u8 = kani::any();
    unsafe { peek(&x as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(peek)]
fn ub_contract_replace_inline_const() {
    caller();
}
