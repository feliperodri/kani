// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z mem-predicates -Z unstable-options --cbmc-args --object-bits 12

//! With a precondition that excludes the aliased placement, the proof verifies, and the
//! precondition fails at the aliased call of the stub.

#[kani::modifies(r2)]
unsafe fn write_then_read_inner(r2: &mut u8, p: *const u8) -> u8 {
    *r2 = 1;
    unsafe { *p }
}

#[kani::footprint(rd(r), wr(r), rd(p))]
#[kani::requires(!kani::mem::same_allocation(r as *const u8, p))]
#[kani::modifies(r)]
unsafe fn via_inner(r: *mut u8, p: *const u8) -> u8 {
    unsafe { write_then_read_inner(&mut *r, p) }
}

#[kani::proof_for_contract(via_inner)]
fn check_via_inner() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    let pa = &raw mut a;
    if kani::any() {
        unsafe { via_inner(pa, pa) };
    } else {
        unsafe { via_inner(pa, &b as *const u8) };
    }
}

#[kani::proof]
#[kani::stub_verified(via_inner)]
fn aliased_call() {
    let mut x = 0u8;
    let p = &raw mut x;
    let _ = unsafe { via_inner(p, p) };
}
