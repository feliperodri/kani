// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts -Z stubbing

//! A replaced call inside a contract clause is supported: the checks ignore what a clause
//! does, so they would ignore the function's body there too. `dec`'s precondition calls
//! `nonzero`, which the harness replaces by its contract; `dec` itself runs with its body.

#[kani::requires(true)]
#[kani::ensures(|r: &bool| *r == (unsafe { *p } != 0))]
unsafe fn nonzero(p: *const u8) -> bool {
    unsafe { *p != 0 }
}

#[kani::requires(unsafe { nonzero(p) })]
#[kani::modifies(p)]
unsafe fn dec(p: *mut u8) {
    unsafe { *p -= 1 };
}

fn caller() {
    let mut x = 1u8;
    let p = &mut x as *mut u8;
    let a = unsafe { &mut *p };
    unsafe { dec(a) };
    assert_eq!(x, 0);
}

#[kani::proof_for_contract(nonzero)]
fn check_nonzero() {
    let x: u8 = kani::any();
    unsafe { nonzero(&x as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(nonzero)]
fn ok_contract_replace_in_clause() {
    caller();
}
