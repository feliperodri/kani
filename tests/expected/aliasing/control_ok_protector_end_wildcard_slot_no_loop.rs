// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! The control of `ok_loop_contract_protector_end_wildcard_slot`, without the loop: the checks
//! decide the protector end and verify. Miri: no UB.

#[inline(never)]
fn f(a: &mut u8) {
    *a = 1;
}

#[kani::proof]
fn control_ok_protector_end_wildcard_slot_no_loop() {
    let mut x = 0u8;
    let p: *mut u8 = &raw mut x;
    let addr = p.expose_provenance();
    let w: &u8 = unsafe { &*core::ptr::with_exposed_provenance::<u8>(addr) };
    let v = *w;
    f(unsafe { &mut *p });
    core::hint::black_box(v);
}
