// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness next_byte_sibling --cbmc-args --object-bits 12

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

#[kani::proof]
#[kani::stub_verified(poke_next)]
fn next_byte_sibling() {
    let mut x = [0u8; 2];
    let px = &raw mut x as *mut u8;
    let q = unsafe { &mut *px.add(1) };
    unsafe { poke_next(&mut *px) };
    *q = 7;
}
