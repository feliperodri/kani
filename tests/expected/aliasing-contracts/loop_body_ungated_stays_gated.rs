// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z unstable-options -Z aliasing-footprints-ungated --cbmc-args --object-bits 12

//! In the ungated mode, the stub of a function whose body has a loop with a contract keeps its
//! gate: the proof's obligations pass through the loop's abstraction, which the stub soundness
//! proof does not cover. Without the exclusion the gate check of `caller` passes here (the
//! proof's placement covers the call); the gate's message names the reason.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn fill(p: *mut u8, n: u8) {
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n)]
    #[kani::loop_modifies(&i, p)]
    while i < n {
        unsafe { *p = i };
        i += 1;
    }
}

#[kani::proof_for_contract(fill)]
#[kani::pointer_harness(1)]
fn check_fill() {
    let mut a: u8 = kani::any();
    let n: u8 = kani::any();
    unsafe { fill(&raw mut a, n) };
}

#[kani::proof]
#[kani::stub_verified(fill)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    unsafe { fill(px, 2) };
    let _v = unsafe { *px };
}
