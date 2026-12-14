// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! The undefined behavior of `ok_loop_disabled_ref_dead_write_after`: the loop's write through
//! `p` disables `r`, and `r` is written after the loop. The checks report it at that write.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

#[cfg_attr(kani, kani::proof)]
fn ub_loop_disabled_ref_write_after() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let r = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 3))]
    #[cfg_attr(kani, kani::loop_modifies(&i, p))]
    while i < 3 {
        unsafe {
            *p = 1;
        }
        i += 1;
    }
    *r = 2;
}

fn main() {
    ub_loop_disabled_ref_write_after()
}
