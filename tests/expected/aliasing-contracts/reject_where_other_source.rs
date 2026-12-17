// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

#[kani::footprint(rd(p), returns(keep_mut(p) where q.bytes[0..1] as Active))]
fn first_of(p: *mut u8, q: *mut u8) -> *mut u8 {
    let _ = q;
    p
}

#[kani::proof_for_contract(first_of)]
fn check_first_of() {
    let mut x: u8 = kani::any();
    let _ = first_of(&raw mut x, &raw mut x);
}
