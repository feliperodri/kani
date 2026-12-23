// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A loop invariant that passes a closure that assumes to an intrinsic whose fallback body Kani runs
//! (`contract_check_requires`): the assumption would drop the executions where `a` is not 0, and
//! the undefined behavior after the loop with them (Miri: UB). The walk of the loop's clauses
//! follows the fallback body, so the function fails closed.

#![feature(core_intrinsics, contracts_internals, stmt_expr_attributes, proc_macro_hygiene)]
#![allow(unused, internal_features, incomplete_features)]

fn body(a: u8) {
    let pa = &a as *const u8;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 2 && { core::intrinsics::contract_check_requires(|| { kani::assume(unsafe { *pa } == 0); true }); true }))]
    while i < 2 {
        i += 1;
    }
    let mut c = 0u8;
    let pc = &raw mut c;
    if a != 0 {
        let x = unsafe { &mut *pc };
        unsafe { *pc = 1 };
        *x = 2;
    }
}

#[cfg(kani)]
#[kani::proof]
fn check_loop() {
    body(kani::any());
}

fn main() {
    body(5);
}
