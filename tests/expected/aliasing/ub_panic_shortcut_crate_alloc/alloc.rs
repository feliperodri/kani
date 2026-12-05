// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts

//! This crate is named `alloc`, like `core` is when verify-rust-std compiles it with Kani, so its
//! own functions that return `!` are candidates for the checks' panic shortcut. `diverge` writes
//! through a pointer derived from a shared reference, then loops forever under a contract: no
//! execution that enters it reaches a failed property, so the checks must instrument it.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
#![allow(invalid_reference_casting)]

fn diverge(p: *mut u8) -> ! {
    unsafe { *p = 1 };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 1)]
    loop {
        i = 1 - i;
    }
}

#[kani::proof]
fn ub_never_crate_alloc() {
    let x = 0u8;
    let r = &x;
    let p = r as *const u8 as *mut u8;
    diverge(p)
}
