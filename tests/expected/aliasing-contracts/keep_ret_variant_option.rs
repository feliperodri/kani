// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! `keep_ret_variant` with an `Option` (`Option::Some` from the result type).

#[kani::footprint(rd(p), returns(ret.Some.0 = keep_shr(p)))]
unsafe fn find(p: *mut u8, c: bool) -> Option<*mut u8> {
    let r: &u8 = unsafe { &*p };
    if c { Some(r as *const u8 as *mut u8) } else { None }
}

#[kani::proof_for_contract(find)]
fn check_find() {
    let mut x: u8 = kani::any();
    let _ = unsafe { find(&raw mut x, kani::any()) };
}
