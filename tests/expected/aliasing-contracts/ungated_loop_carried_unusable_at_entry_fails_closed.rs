// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A loop with a contract carries `cur`, which starts as `q0`, a child of `x` that the write
//! through `p` disabled; iteration 0 writes through it (undefined behavior, Miri with Tree
//! Borrows). The head assumes that every pointer the loop carries is usable where an iteration
//! starts, so the check where the loop starts fails closed: the first head's state is the state
//! there. (`cur` is carried because iteration 1 sets it to `p`.)

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

fn body() {
    let mut x = 0u8;
    let p: *mut u8 = &raw mut x;
    let q0: *mut u8 = unsafe { &mut *p } as *mut u8;
    unsafe { *p = 3 };
    let mut cur: *mut u8 = q0;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2 && core::ptr::eq(cur as *const u8, p as *const u8))]
    #[kani::loop_modifies(&i, &cur, &x)]
    while i < 2 {
        if i == 1 {
            cur = p;
        }
        unsafe { *cur = 7 };
        i += 1;
    }
}

#[kani::proof]
fn harness() {
    body();
}
