// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! `reject_user_fn_marker` in a crate named `kani_core`, the name of one of the crates that the
//! provenance check exempted: Kani's crates are recognized by where the compiler loaded them from,
//! not by their names, and no crate is exempt.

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
