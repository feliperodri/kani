// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts -Z stubbing

//! `bump` writes its protected argument `r`, which makes it Active, and then reads through the
//! aliasing raw pointer `p`. A foreign read of a protected Active reference is UB inside `bump`.
//! The contract's replacement writes `r` but never reads through `p`: it must not verify.

#[kani::modifies(r)]
unsafe fn bump(r: &mut u8, p: *const u8) -> u8 {
    *r = 1;
    unsafe { *p }
}

fn caller() {
    let mut x = 7u8;
    let p = &mut x as *mut u8;
    let r = unsafe { &mut *p };
    let _v = unsafe { bump(r, p) };
}

#[kani::proof_for_contract(bump)]
fn check_bump() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { bump(&mut a, &b as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(bump)]
fn ub_contract_replace_protector_read() {
    caller();
}
