// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options -Z aliasing-footprints-ungated --cbmc-args --object-bits 12

//! Footprints cannot declare nodes (keep groups, `Cell` keeps as members of a node) yet. When they
//! can, a declared node goes on the ungated mode's exclusion list (`Footprint::ungated_exclusions`)
//! until the stub soundness proof covers it, and this test becomes its test there: GATED.

#[kani::footprint(node g = keep_mut(p), returns(keep_mut(g)))]
fn id(p: *mut u8) -> *mut u8 {
    p
}

#[kani::proof]
fn caller() {
    let mut x = 0u8;
    let _ = id(&raw mut x);
}
