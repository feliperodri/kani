// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! As `ok_loop_contract_root_constant_index`, but after the call the code writes byte 0 through a
//! pointer derived from the reborrow of byte 1: `x`'s protector ended with an implicit write at
//! byte 0, which the loop wrote, and that disabled the reborrow there. The root of `x`'s tag counts
//! at byte 0, so the head still lets the loop write it.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn f(x: &mut [u8; 2], p: *mut [u8; 2]) -> *mut u8 {
    let xp: *mut [u8; 2] = &raw mut *x;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, xp)]
    while i < 2 {
        x[0] = i;
        i += 1;
    }
    let z: &mut u8 = unsafe { &mut (*p)[1] };
    z as *mut u8
}

#[kani::proof]
fn ub_loop_contract_root_constant_index() {
    let mut arr = [0u8; 2];
    let p: *mut [u8; 2] = &raw mut arr;
    let x: &mut [u8; 2] = unsafe { &mut *p };
    let zp = f(x, p);
    unsafe { *zp.sub(1) = 5 };
}
