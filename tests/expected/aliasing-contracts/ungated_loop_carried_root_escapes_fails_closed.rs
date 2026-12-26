// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A loop with a contract carries `cur`, which starts as `mp`, a raw pointer of the `&mut` `m`;
//! each iteration writes through it, stores `p` (the root pointer) in `slot`, a target of the loop
//! modifies clause, and reloads `cur` from there. So iteration 1 writes through the root, foreign
//! to `m`, which it disables, and the write after the loop through the copy of `mp` in `slot2`
//! is undefined behavior (Miri, Tree Borrows). The roots evaluated where the loop starts are all
//! below the slot watching `m`; the clause of the pointers the loop carries, checked where
//! iteration 0 ends, sees that `cur` left them, and fails closed. (With the exposure slots, the
//! check of the slots where the iteration ends fails too.)

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

fn body() {
    let mut x = 0u8;
    let p: *mut u8 = &raw mut x;
    let m: &mut u8 = unsafe { &mut *p };
    let mp: *mut u8 = m as *mut u8;
    let mut slot: *mut u8 = mp;
    let holder: *mut *mut u8 = &raw mut slot;
    let mut slot2: *mut u8 = mp;
    let holder2: *mut *mut u8 = &raw mut slot2;
    let mut cur: *mut u8 = mp;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2 && core::ptr::eq(cur as *const u8, p as *const u8) && core::ptr::eq(slot as *const u8, p as *const u8))]
    #[kani::loop_modifies(&i, &cur, &x, &slot)]
    while i < 2 {
        unsafe { *cur = 7 };
        unsafe { *holder = p };
        cur = unsafe { *holder };
        i += 1;
    }
    unsafe { **holder2 = 9 };
}

#[kani::proof]
fn harness() {
    body();
}
