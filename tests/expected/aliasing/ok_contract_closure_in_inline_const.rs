// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts -Z stubbing

//! A function with a contract whose body calls a closure that it builds in an inline `const`
//! block. The closure's parent is that anonymous constant, not the function. It is not the
//! contract's replacement, so the checks treat it like any other code: the contract proof and the
//! caller, which runs the body, both verify. The caller's read through a child of `a` leaves `a`
//! Active.

#[kani::requires(true)]
unsafe fn peek(p: *const u8) -> u8 {
    let read = const { |q: *const u8| unsafe { *q } };
    read(p)
}

fn caller() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let a = unsafe { &mut *p };
    *a = 1;
    let _v = unsafe { peek(a as *const u8) };
    *a = 2;
}

#[kani::proof_for_contract(peek)]
fn check_peek() {
    let x: u8 = kani::any();
    unsafe { peek(&x as *const u8) };
}

#[kani::proof]
fn ok_contract_closure_in_inline_const() {
    caller();
}
