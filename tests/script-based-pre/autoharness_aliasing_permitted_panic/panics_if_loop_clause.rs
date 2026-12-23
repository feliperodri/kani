// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The automatic contract harness of `f` (`panics_if(v > 3)`) checks a contract that permits a
//! panic. The `on_entry` argument of the loop invariant panics where that panic is permitted, which
//! would end the execution before the undefined behavior after the loop (Miri: UB at `*r = 3`):
//! the loop contract fails closed.

#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

fn big(v: u8) -> bool {
    v > 3
}

#[cfg_attr(kani, kani::panics_if(v > 3))]
pub fn f(v: u8) {
    let mut x = 1u8;
    let px = &raw mut x;
    let r = unsafe { &mut *px };
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 1 && on_entry({ if big(v) { panic!("clause") }; 0u8 }) == 0))]
    #[cfg_attr(kani, kani::loop_modifies(&i))]
    while i < 1 {
        i += 1;
    }
    if v > 3 {
        unsafe { *px = 2 };
        *r = 3;
        panic!("big");
    }
}

fn main() {
    let _ = std::panic::catch_unwind(|| f(7));
}
