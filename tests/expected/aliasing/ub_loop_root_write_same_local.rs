// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! The control of `ok_loop_root_write_other_local`: the reference is to the local that the loop
//! writes through the raw pointer, so the read after the loop is undefined behavior.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

#[cfg_attr(kani, kani::proof)]
fn ub_loop_root_write_same_local() {
    let mut x = 0u8;
    let p = &raw mut x;
    let s = unsafe { &*p };
    let _u = *s;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 3))]
    #[cfg_attr(kani, kani::loop_modifies(&i, &x))]
    while i < 3 {
        unsafe { *p = 1 };
        i += 1;
    }
    let _w = *s;
}

fn main() {
    ub_loop_root_write_same_local()
}
