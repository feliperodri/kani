// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! Proved on separate allocations only, where the branch is never taken.

static mut G: u8 = 0;

#[kani::footprint(wr(r))]
#[kani::modifies(r)]
unsafe fn branch_on_alias(r: *mut u8, p: *const u8) {
    if r as *const u8 == p {
        unsafe { *(&raw mut G) = 1 };
    }
    unsafe { *r = 1 };
}

#[kani::proof_for_contract(branch_on_alias)]
fn check_separate() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { branch_on_alias(&raw mut a, &b as *const u8) };
}
