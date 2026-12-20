// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness extra_read --cbmc-args --object-bits 12

//! A false alarm in a footprint stub's replay, with its label. The footprint `[wr(c), rd(q)]` of
//! `store_maybe` is coarse: it reads `q` where the body reads it only when `b` holds. The caller
//! passes `b` false and a `q` that a write through its parent disabled, so the program has no
//! undefined behavior (Miri), but the stub's replay of `rd(q)` reads through a disabled pointer.
//! The report names the item and the function: Kani's proof does not cover reports of a stub's
//! replay, and the message says that the report may be a false alarm. The harness fails, as the
//! gate of footprint stubs does too.

#[kani::footprint(wr(c), rd(q))]
#[kani::modifies(c)]
unsafe fn store_maybe(c: *mut u8, q: *const u8, b: bool) -> u8 {
    unsafe { *c = 1 };
    if b { unsafe { *q } } else { 0 }
}

#[kani::proof_for_contract(store_maybe)]
fn check_store_maybe() {
    let mut a: u8 = kani::any();
    let d: u8 = kani::any();
    unsafe { store_maybe(&raw mut a, &d as *const u8, kani::any()) };
}

#[kani::proof]
#[kani::stub_verified(store_maybe)]
fn extra_read() {
    let mut x = 0u8;
    let mut y = 0u8;
    let p = &raw mut y;
    let r = unsafe { &mut *p };
    let q = r as *const u8;
    unsafe { *p = 2 };
    let _v = unsafe { store_maybe(&raw mut x, q, false) };
}
