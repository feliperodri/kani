// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts -Z stubbing

//! `touch` creates a shared reference from its raw pointer argument and never uses it. The
//! retag alone is a read, which freezes the caller's Active reborrow `a`, so the caller's next
//! write through `a` is UB. Replacing the call by the contract must not verify.

#[kani::requires(true)]
#[kani::ensures(|_: &()| true)]
unsafe fn touch(p: *const u8) {
    let _r: &u8 = unsafe { &*p };
}

fn caller() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let a = unsafe { &mut *p };
    *a = 1;
    unsafe { touch(p) };
    *a = 2;
}

#[kani::proof_for_contract(touch)]
fn check_touch() {
    let x: u8 = kani::any();
    unsafe { touch(&x as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(touch)]
fn ub_contract_replace_retag_only() {
    caller();
}
