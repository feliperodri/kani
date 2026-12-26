// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The program of `expected/aliasing-contracts/ungated_loop_carried_root_escapes_fails_closed`, for
//! `check.sh`: the loop's carried `cur` leaves the roots evaluated where the loop starts (it is
//! reloaded as the root pointer `p`), and the write after the loop through the copy of `mp` is
//! undefined behavior (Miri, Tree Borrows).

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
