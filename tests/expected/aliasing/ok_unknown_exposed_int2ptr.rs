// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A write through a pointer created from an integer is valid when its allocation was exposed
//! (Miri: no UB). Once a pointer whose tag the checks do not know was exposed too (here a pointer
//! made by `transmute` from an integer), they cannot say which exposed pointer the access goes
//! through. They must say so instead of reporting success.

#[kani::proof]
fn ok_unknown_exposed_int2ptr() {
    let mut x = 0u8;
    let mut y = 0u8;
    let addr = &mut x as *mut u8 as usize;
    let unknown: *mut u8 = unsafe { core::mem::transmute(&mut y as *mut u8 as usize) };
    let _exposed = unknown as usize;
    let w = addr as *mut u8;
    unsafe {
        *w = 1;
    }
}
