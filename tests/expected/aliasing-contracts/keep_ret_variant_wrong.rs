// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! `keep_ret_variant` declaring a new mutable borrow (Reserved) for the shared reborrow (Frozen):
//! where the reborrow fills `W`, the declared node is above it, and the end check fails through the
//! variant as without one.

pub enum R {
    Hit(*mut u8),
    Miss,
}

#[kani::footprint(rd(p), returns(ret.Hit.0 = keep_mut(p)))]
unsafe fn find(p: *mut u8, c: bool) -> R {
    let r: &u8 = unsafe { &*p };
    if c { R::Hit(r as *const u8 as *mut u8) } else { R::Miss }
}

#[kani::proof_for_contract(find)]
fn check_find() {
    let mut x: u8 = kani::any();
    let _ = unsafe { find(&raw mut x, kani::any()) };
}
