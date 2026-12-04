// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Exposing a function pointer exposes no memory, and does not keep the checks from deciding a later
// access through a pointer created from an exposed address.
fn g() {}

#[kani::proof]
fn ok_exposed_fn_pointer() {
    let mut a = 0u8;
    let _ = (g as fn()) as usize;
    let addr = (&raw mut a).expose_provenance();
    let p = std::ptr::with_exposed_provenance_mut::<u8>(addr);
    unsafe { *p = 1 };
    assert!(a == 1);
}
