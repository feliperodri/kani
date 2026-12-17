// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A contract's stub cannot create a reference result, so footprints keep raw pointer results only.

#[kani::footprint(rd(r), returns(keep_shr(r)))]
fn view(r: &u8) -> &u8 {
    r
}

#[kani::proof_for_contract(view)]
fn check_view() {
    let x: u8 = kani::any();
    let _ = view(&x);
}
