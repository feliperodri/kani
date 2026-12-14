// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! Two nested loops with contracts. After the inner loop, each outer iteration writes through a
//! raw pointer to the referent of a mutable reference created before the loops, which disables
//! the reference; reading through it after the loops is undefined behavior. The outer loop's
//! state at the head must let the reference be disabled, and the inner loop must not lose it.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn ub_loop_nested_invalidates_ref_after() {
    let mut a: u32 = 0;
    let p: *mut u32 = &raw mut a;
    let r: &mut u32 = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, p)]
    while i < 2 {
        let mut j: u8 = 0;
        #[kani::loop_invariant(j <= 2)]
        #[kani::loop_modifies(&j)]
        while j < 2 {
            j += 1;
        }
        unsafe { *p = 1 };
        i += 1;
    }
    let v: u32 = *r;
    core::hint::black_box(v);
}
