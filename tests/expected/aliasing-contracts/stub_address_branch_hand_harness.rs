// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness same_address --cbmc-args --object-bits 12

//! A known miss, the hypothesis that a contract's harness covers the values of its uses: proved on
//! separate allocations only, the footprint does not describe the branch that writes `G` when both
//! arguments are equal, so the stub misses the undefined behavior at `*g = 6`. The result is GATED,
//! not VERIFIED, while the gate stands. With the generated pointer harness the proof fails
//! (`proof_address_branch_generated`).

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

#[kani::proof]
#[kani::stub_verified(branch_on_alias)]
fn same_address() {
    let g = unsafe { &mut *(&raw mut G) };
    *g = 5;
    let mut x = 0u8;
    let p = &raw mut x;
    unsafe { branch_on_alias(p, p) };
    *g = 6;
}
