// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A variant after a named field: the macro cannot see the field's type, and the path names the
//! enum, `ret.r.R::Hit.0`.

pub enum R {
    Hit(*mut u8),
    Miss,
}

pub struct S {
    pub r: R,
}

#[kani::footprint(rd(p), returns(ret.r.R::Hit.0 = keep_shr(p)))]
unsafe fn find(p: *mut u8) -> S {
    let r: &u8 = unsafe { &*p };
    S { r: R::Hit(r as *const u8 as *mut u8) }
}

#[kani::proof_for_contract(find)]
fn check_find() {
    let mut x: u8 = kani::any();
    let _ = unsafe { find(&raw mut x) };
}
