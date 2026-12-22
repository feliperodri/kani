// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z aliasing-footprints-ungated -Z loop-contracts -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, a loop head that gives a carried pointer a tag fails as undecided after a
//! footprint stub: the stub soundness proof is about a program's events, which such a head is not.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(wr(r))]
#[kani::modifies(r)]
fn set(r: &mut u8) {
    *r = 1;
}

#[kani::proof_for_contract(set)]
fn check_set() {
    let mut a: u8 = kani::any();
    set(&mut a);
}

#[kani::proof]
#[kani::stub_verified(set)]
fn loop_after_stub() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    set(&mut x);
    let p = &raw mut x;
    let mut r = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && core::ptr::eq(r as *const u8, p as *const u8))]
    #[kani::loop_modifies(&i, &r, &x)]
    while i < n {
        let s = &mut *r;
        *s = 1;
        r = s;
        i += 1;
    }
    *r = 2;
}
