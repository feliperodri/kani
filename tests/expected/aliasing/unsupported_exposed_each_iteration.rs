// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Each iteration exposes its own `x` before writing it through the exposed address. From the second
// iteration on, the checks cannot tell this exposure apart from the first iteration's (one CBMC
// object for both), so they report the access as unsupported.
#[kani::proof]
#[kani::unwind(3)]
fn ok_exposed_each_iteration() {
    let mut i = 0;
    while i < 2 {
        let mut x = 0u8;
        let addr = (&raw mut x).expose_provenance();
        let p = std::ptr::with_exposed_provenance_mut::<u8>(addr);
        unsafe { *p = 1 };
        assert!(x == 1);
        i += 1;
    }
}
