// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A `kanitool` attribute is Kani's alone: with the aliasing checks, a user function that takes the
// marker of the function that opens a clause's specification mode does not compile. (In the
// program, the read of `s` is undefined behavior in Tree Borrows.)

#[kanitool::fn_marker = "EnterContractClauseModel"]
#[inline(never)]
fn quiet_on() {}

#[kani::proof]
fn marked() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    quiet_on();
    unsafe { *px = 1 };
    let _w = *s;
}
