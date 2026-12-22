// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z aliasing-footprints-ungated -Z loop-contracts -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, a footprint stub after a loop head that gave a carried pointer a tag
//! keeps its gate closed; the control runs the stub alone.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn set(p: *mut u8) {
    unsafe { *p = 1 };
}

#[kani::proof_for_contract(set)]
#[kani::pointer_harness(1)]
fn check_set() {
    let mut a: u8 = kani::any();
    unsafe { set(&raw mut a) };
}

#[kani::proof]
#[kani::stub_verified(set)]
fn stub_after_loop() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let base = &raw mut x;
    let mut p = base;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && p == base)]
    #[kani::loop_modifies(&i, &p)]
    while i < n {
        p = p.wrapping_add(0);
        i += 1;
    }
    unsafe { set(p) };
}

#[kani::proof]
#[kani::stub_verified(set)]
fn stub_alone() {
    let mut x = 0u8;
    unsafe { set(&raw mut x) };
}
