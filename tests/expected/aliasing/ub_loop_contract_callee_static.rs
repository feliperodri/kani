// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract that reads through a reference to a static and calls a function that
//! writes the static directly, through its root tag: the write disables the reference, and the
//! read in the second iteration is undefined behavior. The static the callee names is a root of
//! the loop, written, so the head does not keep the reference usable.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

static mut G: u8 = 0;

#[inline(never)]
fn poke() {
    unsafe { G = 7 };
}

#[cfg_attr(kani, kani::proof)]
fn ub_loop_contract_callee_static() {
    let pg = &raw mut G;
    let r: &mut u8 = unsafe { &mut *pg };
    *r = 1;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 2))]
    #[cfg_attr(kani, kani::loop_modifies(&i, pg))]
    while i < 2 {
        let _v = *r;
        poke();
        i += 1;
    }
}
