// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts -Z stubbing

//! The replaced function is called through a function pointer. The replacement runs inside the
//! function, so the indirect call reaches it as well. Its read through `p` freezes the caller's
//! Active reborrow `a`, so the caller's next write through `a` is UB: replacing the call must not
//! verify.

#[kani::requires(true)]
unsafe fn peek(p: *const u8) -> u8 {
    unsafe { *p }
}

fn caller() {
    let f: unsafe fn(*const u8) -> u8 = peek;
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let a = unsafe { &mut *p };
    *a = 1;
    let _v = unsafe { f(p) };
    *a = 2;
}

#[kani::proof_for_contract(peek)]
fn check_peek() {
    let x: u8 = kani::any();
    unsafe { peek(&x as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(peek)]
fn ub_contract_replace_fn_ptr() {
    caller();
}
