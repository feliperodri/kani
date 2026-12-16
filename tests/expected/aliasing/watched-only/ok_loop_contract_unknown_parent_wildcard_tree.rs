// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! After the head of a loop with a contract, while the allocation has a wildcard tree, a `Cell`
//! reference, which reads nothing, made through a pointer the loop writes (its tag is unknown at
//! the head), then a write through the allocation's own tree. The unknown tag may be one of the
//! wildcard tree, whose new reference no slot of the checks could watch: after the retag nothing
//! is decided. Miri: no UB.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
use std::cell::Cell;

#[kani::proof]
fn ok_loop_contract_unknown_parent_wildcard_tree() {
    let mut x = 0u8;
    let p: *mut u8 = &raw mut x;
    let addr = p.expose_provenance();
    // A reference made from a pointer created from an integer starts a wildcard tree.
    let w: &mut u8 = unsafe { &mut *core::ptr::with_exposed_provenance_mut::<u8>(addr) };
    *w = 1;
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
