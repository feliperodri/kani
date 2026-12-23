// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A harness that expects no panic calls a function with a correct loop contract, next to one that expects a panic:
//! the rule that fails closed on loop contracts where a panic counts as expected applies to the second harness only,
//! which gets its own codegen unit, so the first verifies. Miri: no UB.

#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]
#![allow(unused)]

fn count(n: u8) -> u8 {
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n))]
    #[cfg_attr(kani, kani::loop_modifies(&i))]
    while i < n {
        i += 1;
    }
    i
}

#[cfg(kani)]
#[kani::proof]
fn check_ok() {
    let n: u8 = kani::any();
    assert!(count(n) == n);
}

#[cfg(kani)]
#[kani::proof]
#[kani::should_panic]
fn check_panics() {
    let v: [u8; 2] = [0; 2];
    let k: usize = kani::any();
    kani::assume(k >= 2 && k < 4);
    let _ = v[k];
}

fn main() {
    assert!(count(3) == 3);
}
