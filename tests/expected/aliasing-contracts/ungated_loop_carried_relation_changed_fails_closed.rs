// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! `ungated_loop_carried_relation_changed_ub` with reads after the loop instead of the writes (Miri: no
//! undefined behavior): the relation between the carried `a` and `p` (both used after the loop)
//! that the head assumes still changes where the iteration ends, so the loop fails closed on that
//! check alone.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

fn body() {
    let mut x = 0u8;
    let p: *mut u8 = &raw mut x;
    let m: &mut u8 = unsafe { &mut *p };
    let mp: *mut u8 = m as *mut u8;
    let mut a: *mut u8 = p;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2 && core::ptr::eq(a as *const u8, p as *const u8))]
    #[kani::loop_modifies(&i, &a)]
    while i < 2 {
        a = mp;
        i += 1;
    }
    let _u = unsafe { *p };
    let _v = unsafe { *a };
}

#[kani::proof]
fn harness() {
    body();
}
