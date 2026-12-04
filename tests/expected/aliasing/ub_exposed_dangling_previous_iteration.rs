// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Exposing a pointer to the first iteration's `x` once it is dead exposes nothing, so the second
// iteration's `x` is never exposed. For CBMC both are one object: the access is unsupported.
#[kani::proof]
#[kani::unwind(3)]
fn ub_exposed_dangling_previous_iteration() {
    let mut old: *mut u8 = std::ptr::null_mut();
    let mut i = 0;
    while i < 2 {
        let mut x = 0u8;
        if i == 0 {
            old = &raw mut x;
        } else {
            let _ = old.expose_provenance();
            let addr = (&raw mut x).addr();
            let p = std::ptr::with_exposed_provenance_mut::<u8>(addr);
            unsafe { *p = 1 };
        }
        let _ = std::hint::black_box(&raw const x);
        i += 1;
    }
}
