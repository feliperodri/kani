// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts -Z stubbing

//! `peek` only reads through its raw pointer argument. That read freezes the caller's Active
//! reborrow `a`, so the caller's next write through `a` is UB. The contract, which `peek`'s
//! proof verifies, says nothing about the read: replacing the call by it must not verify.

#[kani::requires(true)]
#[kani::ensures(|_: &u8| true)]
unsafe fn peek(p: *const u8) -> u8 {
    unsafe { *p }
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
fn ub_contract_replace_raw_read() {
    caller();
}
