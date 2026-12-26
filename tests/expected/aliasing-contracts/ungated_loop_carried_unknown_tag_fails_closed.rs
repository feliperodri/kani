// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A loop with a contract carries `cur`, which iteration 0 loads from `slot`, a target of the loop
//! modifies clause: the head forgets the tags stored there, so the loaded pointer has a tag the
//! checks do not know, and the check where the iteration ends fails closed on it. (`slot` holds
//! `q0`, a child of `x` that the write through `p` disabled, and iteration 1 writes through it:
//! undefined behavior, Miri with Tree Borrows.) The unknown tag passes the other clauses, so this
//! check is the only one that fails.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

fn body() {
    let mut x = 0u8;
    let p: *mut u8 = &raw mut x;
    let q0: *mut u8 = unsafe { &mut *p } as *mut u8;
    unsafe { *p = 3 };
    let mut slot: *mut u8 = q0;
    let holder: *mut *mut u8 = &raw mut slot;
    let mut cur: *mut u8 = p;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2 && core::ptr::eq(cur as *const u8, p as *const u8) && core::ptr::eq(slot as *const u8, p as *const u8))]
    #[kani::loop_modifies(&i, &cur, &x, &slot)]
    while i < 2 {
        if i == 1 {
            unsafe { *cur = 7 };
        }
        cur = unsafe { *holder };
        i += 1;
    }
}

#[kani::proof]
fn harness() {
    body();
}
