// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A keep through a variant of the result, `ret.Hit.0`, with the variant not in scope: the macro
//! writes `R::Hit` from the result type. The body returns a shared reborrow of `p` in `Hit` or
//! nothing: `keep_shr(p)`, and the proof passes.

pub enum R {
    Hit(*mut u8),
    Miss,
}

#[kani::footprint(rd(p), returns(ret.Hit.0 = keep_shr(p)))]
unsafe fn find(p: *mut u8, c: bool) -> R {
    let r: &u8 = unsafe { &*p };
    if c { R::Hit(r as *const u8 as *mut u8) } else { R::Miss }
}

#[kani::proof_for_contract(find)]
fn check_find() {
    let mut x: u8 = kani::any();
    let _ = unsafe { find(&raw mut x, kani::any()) };
}
