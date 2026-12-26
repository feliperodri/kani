// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options -Z aliasing-footprints-ungated --cbmc-args --object-bits 12

//! Two new borrows kept, off the ungated mode's exclusion list. Both kept pointers are
//! below the reborrow `k` the function creates; the end check accepts them, as `k` is Reserved
//! without interior mutability, and the proof passes. The stub soundness proof covers at most one
//! kept pointer below such a reference (the stub's two keeps are siblings, where the body's
//! pointers are below one node), which the driver's record now checks through the proof's
//! below-one cover (`ungated_keeps_below_one_gated`, with the generated pointer harness). Here the
//! record keeps the caller GATED before that, as the proof's harness is not the generated one. The
//! caller only reads through the second pointer before writing through the first, so the stub's
//! sibling keeps raise no false alarm.

#[kani::footprint(rd(p), returns(ret.0 = keep_mut(p)), returns(ret.1 = keep_mut(p)))]
#[kani::ensures(|r: &(*mut u8, *mut u8)| r.0 == p && r.1 == p)]
unsafe fn twice(p: *mut u8) -> (*mut u8, *mut u8) {
    let k: &mut u8 = unsafe { &mut *p };
    let raw = k as *mut u8;
    (k as *mut u8, raw)
}

#[kani::proof_for_contract(twice)]
fn check_twice() {
    let mut x: u8 = kani::any();
    let _ = unsafe { twice(&raw mut x) };
}

#[kani::proof]
#[kani::stub_verified(twice)]
fn caller() {
    let mut x = 0u8;
    let p = &raw mut x;
    let (k, raw) = unsafe { twice(p) };
    let _v = unsafe { *raw };
    unsafe { *k = 2 };
}
