// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// As `ub_exposed_other_allocation`, with a mutable reference into `b` exposed: it allows no
// access to `a`. The reference is never used.
#[kani::proof]
fn ub_exposed_other_allocation_ref() {
    let mut a = 0u8;
    let mut b = 0u8;
    let rb = &mut b;
    let _ = (rb as *mut u8).expose_provenance();
    let addr = (&raw mut a).addr();
    let p = std::ptr::with_exposed_provenance_mut::<u8>(addr);
    unsafe { *p = 1 };
}
