// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A loop body that exposes its own `x` and writes it through the exposed address is checked as long
// as no earlier iteration's `x` ended (here the loop runs at most once).
#[kani::proof]
#[kani::unwind(2)]
fn ok_exposed_in_loop() {
    let n: u8 = if kani::any() { 1 } else { 0 };
    let mut i = 0;
    while i < n {
        let mut x = 0u8;
        let addr = (&raw mut x).expose_provenance();
        let p = std::ptr::with_exposed_provenance_mut::<u8>(addr);
        unsafe { *p = 1 };
        assert!(x == 1);
        i += 1;
    }
}
