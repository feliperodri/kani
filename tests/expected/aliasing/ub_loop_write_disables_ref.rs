// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A write through the parent in a loop disables a reference created before the loop. The loop is
//! abstracted by its contract: the checks must carry the tag tree through the loop head.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

#[cfg_attr(kani, kani::proof)]
fn ub_loop_write_disables_ref() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let r = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 3))]
    while i < 3 {
        unsafe {
            *p = 1;
        }
        i += 1;
    }
    *r = 2;
}

fn main() {
    ub_loop_write_disables_ref()
}
