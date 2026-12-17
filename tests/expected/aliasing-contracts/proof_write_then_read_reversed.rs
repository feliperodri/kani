// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z mem-predicates -Z unstable-options --cbmc-args --object-bits 12

//! Each instance of the monitor is checked alone: the reversed order leaves the caller's parent of
//! `r` Active where the body leaves it Frozen, so the reversed footprint fails, and verifies once a
//! precondition excludes the placement where the order matters.

#[kani::footprint(rd(p), wr(r))]
#[kani::modifies(r)]
unsafe fn write_then_read_rev(r: &mut u8, p: *const u8) -> u8 {
    *r = 1;
    unsafe { *p }
}

#[kani::proof_for_contract(write_then_read_rev)]
fn check_reversed() {
    let mut a: u8 = kani::any();
    let p = &raw mut a;
    unsafe { write_then_read_rev(&mut *p, p) };
}

#[kani::footprint(rd(p), wr(r))]
#[kani::requires(!kani::mem::same_allocation(r as *const u8, p))]
#[kani::modifies(r)]
unsafe fn write_then_read_disjoint(r: &mut u8, p: *const u8) -> u8 {
    *r = 1;
    unsafe { *p }
}

#[kani::proof_for_contract(write_then_read_disjoint)]
fn check_disjoint() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { write_then_read_disjoint(&mut a, &b as *const u8) };
}
