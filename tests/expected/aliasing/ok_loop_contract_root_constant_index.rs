// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract that writes `x[0]` of a protected reference to an array, then a reborrow
//! of `x`'s other byte through another pointer: a foreign read of a byte the loop never touches,
//! which leaves `x` Reserved there (conflicted, as it is protected). The index is a constant, so
//! the root of `x`'s tag counts only at byte 0, and the head keeps `x`'s permission at byte 1.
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
fn ok_loop_contract_root_constant_index() {
    let mut arr = [0u8; 2];
    let p: *mut [u8; 2] = &raw mut arr;
    let x: &mut [u8; 2] = unsafe { &mut *p };
    let zp = f(x, p);
    unsafe { *zp = 5 };
}
