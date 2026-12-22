// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The proof only calls the function with both arguments in one allocation, where the body writes
//! nothing, so the footprint `rd(q)` verifies. The caller passes two allocations: one pointer
//! argument per allocation at every byte, the placement check's separate-allocations case, which
//! relies on the proof having had such a call. Every footprint proof now covers a return from a
//! call with each pointer argument alone in its allocation, and the ungated mode counts the proof
//! only if that cover is satisfied.

#[kani::footprint(rd(q))]
#[kani::modifies(p)]
unsafe fn copy_if_distinct(p: *mut u8, q: *const u8) {
    if !core::ptr::eq(p as *const u8, q) {
        unsafe { *p = *q };
    }
}

#[kani::proof_for_contract(copy_if_distinct)]
fn check_copy_if_distinct() {
    let mut a: u8 = kani::any();
    let p = &raw mut a;
    unsafe { copy_if_distinct(p, p) };
}

#[kani::proof]
#[kani::stub_verified(copy_if_distinct)]
fn caller() {
    let mut x = 0u8;
    let y = 7u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    unsafe { copy_if_distinct(px, &y) };
    let _v = *s;
}
