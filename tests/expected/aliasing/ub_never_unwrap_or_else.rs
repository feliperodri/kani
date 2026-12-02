// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts

//! `Option::<!>::unwrap_or_else` returns `T = !` and runs its closure: a protector violation in
//! the closure (a write through the parent of a protected `&mut` argument, then a write through
//! the argument) must be reported, although the closure then loops forever under a contract.

#![feature(never_type)]
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

fn take(r: &mut u8, p: *mut u8) -> ! {
    unsafe { *p = 2 };
    *r = 3;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 1)]
    loop {
        i = 1 - i;
    }
}

#[kani::proof]
fn ub_never_unwrap_or_else() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let o: Option<!> = None;
    o.unwrap_or_else(|| take(unsafe { &mut *p }, p))
}
