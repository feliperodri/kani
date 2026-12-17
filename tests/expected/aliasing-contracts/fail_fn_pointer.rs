// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint proof fails closed at a call through a function pointer: callers choose the callee.

#[kani::footprint()]
#[kani::requires(true)]
fn apply(f: fn()) {
    f()
}

fn nop() {}

#[kani::proof_for_contract(apply)]
fn check_apply() {
    apply(nop);
}
