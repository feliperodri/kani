// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `x` is never exposed (`addr` does not expose), so a write to it through a pointer created from
//! an integer is UB (Miri: no exposed pointer allows it), even though another pointer was exposed.
//! That exposed pointer's tag is unknown to the checks, but it points into another allocation
//! (`y`), and an exposed pointer with an unknown tag only matters for its own allocation
//! (`aliasing_expose`). So the checks still decide the access to `x` and report the UB. If both
//! pointed into the same allocation, they would report that they cannot check the access.

#[kani::proof]
fn ub_unknown_exposed_nothing_exposed() {
    let mut x = 0u8;
    let mut y = 0u8;
    let addr = (&mut x as *mut u8).addr();
    let unknown: *mut u8 = unsafe { core::mem::transmute(&mut y as *mut u8 as usize) };
    let _exposed = unknown as usize;
    let w = core::ptr::with_exposed_provenance_mut::<u8>(addr);
    unsafe {
        *w = 1;
    }
}
