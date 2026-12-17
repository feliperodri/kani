// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! The argument points into the static: two unprotected sources (the static and `p`) at one byte,
//! which `p` writes: its proof ran with the sources apart, so the stub fails closed.

static mut S: u8 = 0;

#[kani::footprint(rd(static S), wr(p))]
#[kani::modifies(p)]
unsafe fn copy_s(p: *mut u8) {
    unsafe { *p = S };
}

#[kani::proof_for_contract(copy_s)]

fn check_copy_s() {
    let mut x: u8 = kani::any();
    unsafe { copy_s(&raw mut x) };
}

#[kani::proof]
#[kani::stub_verified(copy_s)]
fn caller() {
    unsafe { copy_s(&raw mut S) };
}
