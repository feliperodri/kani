// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness no_sibling --cbmc-args --object-bits 12

#[kani::footprint(wr(r))]
#[kani::modifies(r)]
fn set(r: &mut u8, v: u8) {
    *r = v;
}

#[kani::proof_for_contract(set)]
fn check_set() {
    let mut a: u8 = kani::any();
    set(&mut a, kani::any());
}

#[kani::proof]
#[kani::stub_verified(set)]
fn no_sibling() {
    let mut x = 0u8;
    set(&mut x, 7);
    let _v = x;
}
