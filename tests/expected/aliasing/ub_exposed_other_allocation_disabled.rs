// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The only exposed pointer into `a` was disabled by a write through its parent; the exposed root of
// `b` does not allow the write to `a` either.
#[kani::proof]
fn ub_exposed_other_allocation_disabled() {
    let mut a = 0u8;
    let mut b = 0u8;
    let r = &raw mut a;
    let r2 = unsafe { &mut *r };
    let addr = (r2 as *mut u8).expose_provenance();
    unsafe { *r = 5 };
    let _ = (&raw mut b).expose_provenance();
    let p = std::ptr::with_exposed_provenance_mut::<u8>(addr);
    unsafe { *p = 1 };
    let _ = std::hint::black_box(&raw const b);
}
