// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! The twin of `loop_contract_clause_panic_permitted_fails_closed` without the UB: the function still fails closed,
//! as every function with a loop contract does in the check of a contract that permits a panic. Miri: no UB.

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
        *r = 3;
        unsafe { *px = 2 };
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
