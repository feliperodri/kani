// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! Footprints cannot declare nodes (keep groups, `Cell` keeps as members of a node) yet. When they
//! can, a node goes on the exclusion list (`Footprint::gate_exclusions`) of a later version that
//! lifts the gate until the stub soundness proof covers it, and this test becomes its test: GATED.

#[kani::footprint(node g = keep_mut(p), returns(keep_mut(g)))]
fn id(p: *mut u8) -> *mut u8 {
    p
}

#[kani::proof]
fn caller() {
    let mut x = 0u8;
    let _ = id(&raw mut x);
}
