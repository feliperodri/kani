// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Exposure is per allocation: exposing `b` lets no pointer created from an integer access `a`,
// whose address is taken without exposing it.
#[kani::proof]
fn ub_exposed_other_allocation() {
    let mut a = 0u8;
    let mut b = 0u8;
    let _ = (&raw mut b).expose_provenance();
    let addr = (&raw mut a).addr();
    let p = std::ptr::with_exposed_provenance_mut::<u8>(addr);
    unsafe { *p = 1 };
    let _ = std::hint::black_box(&raw const b);
}
