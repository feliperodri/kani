// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The control of `fail_two_calls_alloc_ub_after`: one call, which allocates the object, and
//! nothing after it. The proof passes. (The object is leaked, which Kani does not check by default;
//! Miri runs it with `-Zmiri-ignore-leaks`.)

#[kani::footprint()]
fn make() -> *mut u8 {
    Box::into_raw(Box::new(7u8))
}

#[kani::proof_for_contract(make)]
fn check_make() {
    let _p = make();
}
