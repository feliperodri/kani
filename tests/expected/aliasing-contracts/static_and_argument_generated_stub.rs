// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! The generated pointer harness never places an argument in a static, so it does not lift the
//! failure for two unprotected sources at a written byte where a static is one of the sources.

static mut S: u8 = 0;

#[kani::footprint(rd(static S), wr(p))]
#[kani::modifies(p)]
unsafe fn copy_s(p: *mut u8) {
    unsafe { *p = S };
}

#[kani::proof_for_contract(copy_s)]
#[kani::pointer_harness(1)]
fn check_copy_s() {
    let mut x: u8 = kani::any();
    unsafe { copy_s(&raw mut x) };
}

#[kani::proof]
#[kani::stub_verified(copy_s)]
fn caller() {
    unsafe { copy_s(&raw mut S) };
}
