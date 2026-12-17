// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A user function with the marker of a Kani model would be that model: with the aliasing checks,
//! `kanitool` attributes that Kani's macros did not write are rejected, and Kani recognizes its
//! models and hooks only in its own library.

#[kanitool::fn_marker = "EnterContractClauseModel"]
#[inline(never)]
fn quiet() {}

#[kani::proof]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    quiet();
    unsafe { *px = 1 };
    let _w = *s;
}
