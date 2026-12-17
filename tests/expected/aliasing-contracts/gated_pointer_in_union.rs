// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! As `gated_pointer_nine_deep`, with the pointer in a union, which the placement check for
//! lifting the gate (not in this version) does not walk: the argument is unknown. GATED.

use std::mem::MaybeUninit;

#[kani::footprint(rd(p))]
#[kani::modifies(p)]
unsafe fn store_if_same(p: *mut u8, q: MaybeUninit<*const u8>) -> u8 {
    let q = unsafe { q.assume_init() };
    if core::ptr::eq(p as *const u8, q) {
        unsafe { *p = 1 };
    }
    unsafe { *p }
}

#[kani::proof_for_contract(store_if_same)]
fn check_store_if_same() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    let _ = unsafe { store_if_same(&raw mut a, MaybeUninit::new(&b as *const u8)) };
}

#[kani::proof]
#[kani::stub_verified(store_if_same)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let _v = unsafe { store_if_same(px, MaybeUninit::new(px as *const u8)) };
    let _w = *s;
}
