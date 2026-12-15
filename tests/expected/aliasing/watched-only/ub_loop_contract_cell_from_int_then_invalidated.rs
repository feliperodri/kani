// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! `ok_loop_contract_cell_from_int_after_head` with undefined behavior after the retag: the
//! write through the raw pointer disables a shared reference, which is then read (Miri: UB). The
//! checks decide nothing after the retag, so they report the read as undecided.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
use std::cell::Cell;

#[kani::proof]
fn ub_loop_contract_cell_from_int_then_invalidated() {
    let mut x = 0u8;
    let p: *mut u8 = &raw mut x;
    let r: &u8 = unsafe { &*p };
    let addr = p.expose_provenance();
    let mut i = 0u8;
    #[kani::loop_invariant(i <= 1)]
    #[kani::loop_modifies(&i)]
    while i < 1 {
        i += 1;
    }
    let c: &Cell<u8> = unsafe { &*core::ptr::with_exposed_provenance::<Cell<u8>>(addr) };
    core::hint::black_box(c as *const Cell<u8>);
    unsafe { *p = 3 };
    let v = *r;
    core::hint::black_box(v);
}
