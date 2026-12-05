// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract writes through one of two mutable references to a static, both
//! created before the loop. The write is foreign to the other reference, which no write of the
//! loop is local to: the state at the loop head keeps it from becoming Active, but must still
//! let the write disable it. Reading through it after the loop is undefined behavior.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

static mut S: i32 = 0;

#[kani::proof]
fn ub_loop_sibling_write_disables_reserved() {
    let ps: *mut i32 = &raw mut S;
    let r: &mut i32 = unsafe { &mut *ps };
    let q: &mut i32 = unsafe { &mut *ps };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, ps)]
    while i < 2 {
        *q = 1;
        i += 1;
    }
    let v: i32 = *r;
    let _ = v;
}
