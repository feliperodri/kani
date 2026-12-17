// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A variant inside a tuple of the result, `ret.1.Hit.0`: the macro finds the enum through the
//! tuple's type.

pub enum R {
    Hit(*mut u8),
    Miss,
}

#[kani::footprint(rd(p), returns(ret.1.Hit.0 = keep_shr(p)))]
unsafe fn find(p: *mut u8, c: bool) -> (u8, R) {
    let r: &u8 = unsafe { &*p };
    (*r, if c { R::Hit(r as *const u8 as *mut u8) } else { R::Miss })
}

#[kani::proof_for_contract(find)]
fn check_find() {
    let mut x: u8 = kani::any();
    let _ = unsafe { find(&raw mut x, kani::any()) };
}
