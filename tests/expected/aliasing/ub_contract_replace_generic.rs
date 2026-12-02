// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts -Z stubbing

//! The replaced function is generic, so its replacement is a closure of a generic item and is
//! found in the generic body's MIR. Its read through `p` freezes the caller's Active reborrow
//! `a`, so the caller's next write through `a` is UB: replacing the call must not verify.

#[kani::requires(true)]
unsafe fn peek_g<T: Copy>(p: *const T) -> T {
    unsafe { *p }
}

fn caller() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let a = unsafe { &mut *p };
    *a = 1;
    let _v = unsafe { peek_g::<u8>(p) };
    *a = 2;
}

#[kani::proof_for_contract(peek_g)]
fn check_peek_g() {
    let x: u8 = kani::any();
    unsafe { peek_g::<u8>(&x as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(peek_g)]
fn ub_contract_replace_generic() {
    caller();
}
