// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_outer --cbmc-args --object-bits 12

//! A nested stub fails closed too: `outer` passes `inner` two unprotected pointers to the byte it
//! writes; `inner`'s footprint has the wrong order, unseen by its proof on separate allocations.

#[kani::footprint(rd(p), wr(q))]
#[kani::modifies(q)]
unsafe fn inner(q: *mut u8, p: *const u8) -> u8 {
    unsafe { *q = 1 };
    unsafe { *p }
}

#[kani::proof_for_contract(inner)]
fn check_inner() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { inner(&raw mut a, &b as *const u8) };
}

#[kani::footprint(rd(q), wr(q))]
#[kani::modifies(q)]
unsafe fn outer(q: *mut u8) {
    let q2 = unsafe { &mut *q } as *mut u8;
    unsafe { inner(q2, q) };
    unsafe { *q2 = 2 };
}

#[kani::proof_for_contract(outer)]
#[kani::stub_verified(inner)]
fn check_outer() {
    let mut a: u8 = kani::any();
    unsafe { outer(&raw mut a) };
}
