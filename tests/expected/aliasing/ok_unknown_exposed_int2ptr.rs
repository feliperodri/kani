// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A write through a pointer created from an integer is valid when its allocation was exposed
//! (Miri: no UB). A pointer whose tag the checks do not know is exposed too (made by `transmute`
//! from an integer), but it points into another allocation (`y`). An exposed pointer with an
//! unknown tag only matters for its own allocation (`aliasing_expose`), so the checks still decide
//! the access to `x` and verify. If both pointed into the same allocation, they would report that
//! they cannot check the access.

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
