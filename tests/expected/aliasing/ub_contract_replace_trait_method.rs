// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts -Z stubbing

//! The replaced function is a trait impl's method, named by a qualified path: its replacement's
//! parent is an associated item. Its read through `p` freezes the caller's Active reborrow `a`,
//! so the caller's next write through `a` is UB: replacing the call must not verify.

trait Peek {
    unsafe fn peek(p: *const u8) -> u8;
}

struct S;

impl Peek for S {
    #[kani::requires(true)]
    unsafe fn peek(p: *const u8) -> u8 {
        unsafe { *p }
    }
}

fn caller() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let a = unsafe { &mut *p };
    *a = 1;
    let _v = unsafe { <S as Peek>::peek(p) };
    *a = 2;
}

#[kani::proof_for_contract(<S as Peek>::peek)]
fn check_peek() {
    let x: u8 = kani::any();
    unsafe { <S as Peek>::peek(&x as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(<S as Peek>::peek)]
fn ub_contract_replace_trait_method() {
    caller();
}
