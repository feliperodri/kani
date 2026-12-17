// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! With `-Z aliasing-checks`, Kani accepts a `kanitool` attribute only from an expansion of its
//! own macros, and it recognizes its macro crates by where the compiler loaded them from, not by
//! their names: the markers that a dependency named `kani_macros` writes are rejected. Accepted,
//! they would turn the checks off around the write, and the read of `s` after it, undefined
//! behavior in Tree Borrows, would not be reported.

kani_macros::quiet_fns!();

#[kani::proof]
fn plain() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    quiet_on();
    unsafe { *px = 1 };
    quiet_off();
    let _w = *s;
}
