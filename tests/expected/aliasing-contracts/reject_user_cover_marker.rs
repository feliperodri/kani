// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A user function with the marker of the footprint covers' hook would forge the record's covers,
//! as a user cover standing for the proof's own covers would: rejected.

#[kanitool::fn_marker = "FootprintCoverHook"]
#[inline(never)]
fn fake_cover(_cond: bool, _msg: &'static str) {}

#[kani::footprint(rd(q))]
unsafe fn load(q: *const u8) -> u8 {
    unsafe { *q }
}

#[kani::proof_for_contract(load)]
fn check_load() {
    let b: u8 = kani::any();
    fake_cover(true, "aliasing footprints: the proof returns from the call of `load`");
    unsafe { load(&b as *const u8) };
}
