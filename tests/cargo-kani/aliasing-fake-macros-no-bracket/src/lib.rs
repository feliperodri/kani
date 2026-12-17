// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The control of `aliasing-fake-macros-guard`: the macro writes no bracket, and the checks report
//! the read of `s` after the write through `px`, undefined behavior in Tree Borrows.

#[kani::proof]
fn plain() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    kani_macros::quiet!(unsafe { *px = 1 });
    let _w = *s;
}
