// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Exposing a pointer one past the end of `a` exposes `a`'s allocation.
#[kani::proof]
fn ok_exposed_one_past_end() {
    let mut a = [0u8; 2];
    let base = &raw mut a as *mut u8;
    let _ = base.wrapping_add(2).expose_provenance();
    let p = std::ptr::with_exposed_provenance_mut::<u8>(base.addr());
    unsafe { *p = 1 };
    assert!(a[0] == 1);
}
