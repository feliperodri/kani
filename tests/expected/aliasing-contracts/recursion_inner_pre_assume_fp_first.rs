// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! `recursion_inner_pre_assume` with the footprint above the precondition: the attributes expand
//! top-down, and the inner call's stub still starts before the precondition.

#[kani::footprint(rd(p))]
#[kani::requires(n != 1 || { kani::assume(false); true })]
#[kani::recursion]
unsafe fn f(p: *mut u8, n: u8) {
    if n > 0 {
        unsafe { f(p, n - 1) };
    }
    unsafe { *p = 1 };
}

#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    unsafe { f(&raw mut a, 2) };
}
