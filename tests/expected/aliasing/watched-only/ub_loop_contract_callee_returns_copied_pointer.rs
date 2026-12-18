// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A loop's callee copies a pointer out of a holder into its own local and returns it, and the loop
//! writes through it (a modifies clause names the array), which invalidates a reference read
//! after the loop: undefined behavior there, as in Miri.
//!
//! Watched-tag monitor only: under the tag-table monitor, CBMC's loop contract instrumentation
//! of this harness needs more memory than the suite gives it.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
#![allow(unused)]

struct Holder {
    p: *mut u8,
}

#[inline(never)]
fn get(h: &Holder) -> *mut u8 {
    let mut q: *mut u8 = std::ptr::null_mut();
    unsafe { std::ptr::copy_nonoverlapping(&h.p as *const *mut u8, &mut q as *mut *mut u8, 1) };
    q
}

#[kani::proof]
fn ub_loop_contract_callee_returns_copied_pointer() {
    let mut a: [u8; 2] = [1, 2];
    let p: *mut u8 = &raw mut a as *mut u8;
    let r: &u8 = unsafe { &*p };
    let h = Holder { p };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &a)]
    while i < 2 {
        if i == 1 {
            let q = get(&h);
            unsafe { *q = 9 };
        }
        i += 1;
    }
    let v = *r;
}
