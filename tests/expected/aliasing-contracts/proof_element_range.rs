// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

#[kani::footprint(wr(v[i..i + 1]))]
#[kani::requires(i < 4)]
#[kani::modifies(&mut v[i])]
fn set_at(v: &mut [u8; 4], i: usize) {
    v[i] = 9;
}

#[kani::proof_for_contract(set_at)]
fn check_set_at() {
    let mut v: [u8; 4] = kani::any();
    set_at(&mut v, kani::any());
}
