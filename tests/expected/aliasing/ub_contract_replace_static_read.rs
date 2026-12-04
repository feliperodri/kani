// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts -Z stubbing

//! `get` takes no pointer: it reads a static, which freezes the caller's Active reference `a`
//! into that static, so the caller's next write through `a` is UB. Replacing the call by the
//! contract must not verify.

static mut X: u8 = 0;

#[kani::ensures(|_: &u8| true)]
fn get() -> u8 {
    unsafe { X }
}

fn caller() {
    let a = unsafe { &mut *core::ptr::addr_of_mut!(X) };
    *a = 1;
    let _v = get();
    *a = 2;
}

#[kani::proof_for_contract(get)]
fn check_get() {
    get();
}

#[kani::proof]
#[kani::stub_verified(get)]
fn ub_contract_replace_static_read() {
    caller();
}
