// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The first box was exposed and freed; the second, never exposed, is accessed through a pointer
// created from its address.
#[kani::proof]
fn ub_exposed_freed_box() {
    let b1 = Box::new(0u8);
    let _ = (&raw const *b1).expose_provenance();
    drop(b1);
    let mut b2 = Box::new(0u8);
    let addr = (&raw mut *b2).addr();
    let p = std::ptr::with_exposed_provenance_mut::<u8>(addr);
    unsafe { *p = 1 };
    let _ = std::hint::black_box(&raw const *b2);
}
