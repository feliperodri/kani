// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Each call of `f` has a new `x`: the exposure of the first call's `x` does not allow the second call
// to access its own `x` through a pointer created from its address.
#[inline(never)]
fn f(first: bool) {
    let mut x = 0u8;
    if first {
        let _ = (&raw mut x).expose_provenance();
    } else {
        let addr = (&raw mut x).addr();
        let p = std::ptr::with_exposed_provenance_mut::<u8>(addr);
        unsafe { *p = 1 };
    }
    let _ = std::hint::black_box(&raw const x);
}

#[kani::proof]
fn ub_exposed_previous_call() {
    f(true);
    f(false);
}
