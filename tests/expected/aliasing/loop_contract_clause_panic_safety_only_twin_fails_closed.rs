// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --prove-safety-only --cbmc-args --object-bits 12

//! The twin of `loop_contract_clause_panic_safety_only_fails_closed` without the UB: the function still fails
//! closed, as every function with a loop contract does under `--prove-safety-only`. Miri: no UB.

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
    *r = 3;
    unsafe { *px = 2 };
}

#[cfg(kani)]
#[kani::proof]
fn check_f() {
    f(kani::any())
}

fn main() {
    f(2)
}
