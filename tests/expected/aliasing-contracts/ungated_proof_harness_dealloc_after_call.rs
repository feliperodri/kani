// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the harness frees, after the call, the memory through a shared reference's
//! pointer that the call's write disabled: a deallocation writes, so it fails as undecided like an
//! access, where it used to pass unchecked.

use std::alloc::{Layout, alloc, dealloc};

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn store(p: *mut u8) {
    unsafe { *p = 1 };
}

#[kani::proof_for_contract(store)]
fn check_dealloc() {
    let l = Layout::new::<u8>();
    let raw = unsafe { alloc(l) };
    if raw.is_null() {
        return;
    }
    unsafe { *raw = 0 };
    let r: &u8 = unsafe { &*raw };
    let q = r as *const u8 as *mut u8;
    unsafe { store(raw) };
    unsafe { dealloc(q, l) };
}
