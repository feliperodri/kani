// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A byte range relative to the source may leave its pointee.

#[kani::footprint(wr(r.bytes[1..2]))]
#[kani::modifies((r as *const u8).wrapping_add(1))]
unsafe fn poke_next(r: &mut u8) {
    let p = r as *mut u8;
    unsafe { *p.add(1) = 7 };
}

#[kani::proof_for_contract(poke_next)]
fn check_poke_next() {
    let mut v: [u8; 2] = kani::any();
    unsafe { poke_next(&mut v[0]) };
}
