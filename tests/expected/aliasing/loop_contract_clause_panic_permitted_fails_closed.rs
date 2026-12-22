// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! In the check of a contract with `panics_if`, a panic the clause permits ends the execution without a failure: an
//! `on_entry` argument that panics where the clause holds would cut the run before the UB after the loop, which the
//! program reaches (it never evaluates the clause): the function fails closed. Miri: UB at `*r = 3`.

#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]
#![allow(unused, unreachable_code)]

fn big(v: u8) -> bool {
    v > 3
}

#[cfg_attr(kani, kani::panics_if(v > 3))]
fn f(v: u8) {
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

#[cfg(kani)]
#[kani::proof_for_contract(f)]
fn check_f() {
    f(kani::any())
}

fn main() {
    let _ = std::panic::catch_unwind(|| f(7));
}
