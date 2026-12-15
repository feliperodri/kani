// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! After the head of a loop with a contract, a `Cell` reference made from a pointer created from
//! an integer, which reads nothing, then a write through the allocation's own tree. The head
//! copies the wildcard trees from where the loop started, so the checks do not know the trees of
//! the iterations it stands for: after a retag through a pointer created from an integer, nothing
//! is decided. Miri: no UB.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
use std::cell::Cell;

#[kani::proof]
fn ok_loop_contract_cell_from_int_after_head() {
    let mut x = 0u8;
    let p: *mut u8 = &raw mut x;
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
}
