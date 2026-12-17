// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness aliased --cbmc-args --object-bits 12

//! Two protected references to one byte: the second entry retag's read makes the first conflicted,
//! and the footprint's write through it is undefined behavior.

#[kani::footprint(rd(a), rd(b), wr(a), wr(b))]
#[kani::modifies(a, b)]
fn swap_vals(a: &mut u8, b: &mut u8) {
    let t = *a;
    *a = *b;
    *b = t;
}

#[kani::proof_for_contract(swap_vals)]
fn check_swap() {
    let mut x: u8 = kani::any();
    let mut y: u8 = kani::any();
    swap_vals(&mut x, &mut y);
}

#[kani::proof]
#[kani::stub_verified(swap_vals)]
fn aliased() {
    let mut x = 1u8;
    let p = &raw mut x;
    swap_vals(unsafe { &mut *p }, unsafe { &mut *p });
}
