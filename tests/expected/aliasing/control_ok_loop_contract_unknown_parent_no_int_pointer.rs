// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! `ok_loop_contract_unknown_parent_wildcard_tree` without a pointer created from an integer:
//! the allocation has no wildcard tree, so after the retag through the unknown tag of the pointer
//! the loop writes, the write is checked. Miri: no UB.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
use std::cell::Cell;

#[kani::proof]
fn control_ok_loop_contract_unknown_parent_no_int_pointer() {
    let mut x = 0u8;
    let p: *mut u8 = &raw mut x;
    let mut q: *mut u8 = p;
    let mut i = 0u8;
    #[kani::loop_invariant(i <= 1 && q == p)]
    #[kani::loop_modifies(&i, &q)]
    while i < 1 {
        q = p;
        i += 1;
    }
    let c: &Cell<u8> = unsafe { &*(q as *const Cell<u8>) };
    core::hint::black_box(c as *const Cell<u8>);
    unsafe { *p = 3 };
}
