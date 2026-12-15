// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! The control of `ok_loop_contract_cell_from_int_after_head`, without the loop: the checks
//! decide the write and verify. Miri: no UB.
use std::cell::Cell;

#[kani::proof]
fn control_ok_cell_from_int_no_loop() {
    let mut x = 0u8;
    let p: *mut u8 = &raw mut x;
    let addr = p.expose_provenance();
    let c: &Cell<u8> = unsafe { &*core::ptr::with_exposed_provenance::<Cell<u8>>(addr) };
    core::hint::black_box(c as *const Cell<u8>);
    unsafe { *p = 3 };
}
