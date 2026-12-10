// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// With `a` and `b` both exposed, a pointer created from `a`'s address writes `a`.
#[kani::proof]
fn ok_exposed_two_allocations() {
    let mut a = 0u8;
    let mut b = 0u8;
    let _ = (&raw mut b).expose_provenance();
    let addr = (&raw mut a).expose_provenance();
    let p = std::ptr::with_exposed_provenance_mut::<u8>(addr);
    unsafe { *p = 1 };
    assert!(a == 1);
    let _ = std::hint::black_box(&raw const b);
}
