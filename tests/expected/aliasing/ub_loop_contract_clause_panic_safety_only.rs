// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --prove-safety-only --cbmc-args --object-bits 12

//! Under `--prove-safety-only`, Kani compiles a panic to an assumption: an `on_entry` argument that panics would cut
//! the run before the UB after the loop, which the program reaches (it never evaluates the clause): the function
//! fails closed. Miri: UB at `*r = 3`.

#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]
#![allow(unused, unreachable_code)]

fn always() -> bool {
    true
}

fn f(n: u8) {
    let mut x = 1u8;
    let px = &raw mut x;
    let r = unsafe { &mut *px };
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n && on_entry({ if always() { panic!("clause") }; 0u8 }) == 0))]
    #[cfg_attr(kani, kani::loop_modifies(&i))]
    while i < n {
        i += 1;
    }
    unsafe { *px = 2 };
    *r = 3;
}

#[cfg(kani)]
#[kani::proof]
fn check_f() {
    f(kani::any())
}

fn main() {
    f(2)
}
