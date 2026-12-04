// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts
//! A Tree Borrows violation in the function under one contract harness fails that harness only.
//! Kani prepares and verifies the crate's other contract harness after it: the failure of one
//! harness, at any stage, is that harness's outcome and never ends the run.

// `r` is derived from the argument; the write through the argument's own pointer disables it.
#[kani::modifies(x)]
fn write_through_disabled(x: &mut i32) {
    let p = x as *mut i32;
    let r = unsafe { &mut *p };
    unsafe { *p = 1 };
    *r = 2;
}

#[kani::requires(*x < 100)]
#[kani::ensures(|r| *r == *x)]
#[kani::modifies(x)]
fn bump(x: &mut u32) -> u32 {
    *x += 1;
    let r = &*x;
    *r
}

#[kani::proof_for_contract(write_through_disabled)]
fn check_write_through_disabled() {
    let mut v: i32 = kani::any();
    write_through_disabled(&mut v);
}

#[kani::proof_for_contract(bump)]
fn check_bump() {
    let mut v: u32 = kani::any();
    bump(&mut v);
}
