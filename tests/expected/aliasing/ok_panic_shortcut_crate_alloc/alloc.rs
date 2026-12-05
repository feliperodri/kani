// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts

//! The control of `panic_shortcut_crate_alloc_ub`: the write goes through a pointer derived from
//! a mutable reference, which Tree Borrows allows.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

fn diverge(p: *mut u8) -> ! {
    unsafe { *p = 1 };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 1)]
    loop {
        i = 1 - i;
    }
}

#[kani::proof]
fn ok_never_crate_alloc() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    diverge(p)
}
