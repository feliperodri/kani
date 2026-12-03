// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Each iteration has a new `x`, and the second iteration's is never exposed. For CBMC the `x` of
// every iteration is the same object, so the checks cannot tell the first exposure apart: they
// report the access as unsupported rather than let the first exposure allow it.
#[kani::proof]
#[kani::unwind(3)]
fn ub_exposed_previous_iteration() {
    let mut i = 0;
    while i < 2 {
        let mut x = 0u8;
        if i == 0 {
            let _ = (&raw mut x).expose_provenance();
        } else {
            let addr = (&raw mut x).addr();
            let p = std::ptr::with_exposed_provenance_mut::<u8>(addr);
            unsafe { *p = 1 };
        }
        let _ = std::hint::black_box(&raw const x);
        i += 1;
    }
}
