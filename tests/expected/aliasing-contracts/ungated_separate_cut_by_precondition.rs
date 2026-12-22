// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The proof's call with separate allocations passes `k = 0`, which the precondition excludes: only
//! the aliased call reaches the body, where it writes nothing. The cover of a call with separate
//! allocations is now at the return of the call, past the precondition's assumption, so this proof
//! does not satisfy it.

#[kani::requires(k == 1)]
#[kani::footprint(rd(q))]
#[kani::modifies(p)]
unsafe fn copy_if_distinct(p: *mut u8, q: *const u8, k: u8) {
    if !core::ptr::eq(p as *const u8, q) {
        unsafe { *p = *q };
    }
}

#[kani::proof_for_contract(copy_if_distinct)]
fn check_copy_if_distinct() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    let p = &raw mut a;
    if kani::any() {
        unsafe { copy_if_distinct(p, p, 1) };
    } else {
        unsafe { copy_if_distinct(p, &b, 0) };
    }
}

#[kani::proof]
#[kani::stub_verified(copy_if_distinct)]
fn caller() {
    let mut x = 0u8;
    let y = 7u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    unsafe { copy_if_distinct(px, &y, 1) };
    let _v = *s;
}
