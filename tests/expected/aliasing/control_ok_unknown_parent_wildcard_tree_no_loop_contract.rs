// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `ok_loop_contract_unknown_parent_wildcard_tree` with a loop without a contract: no head
//! forgets the tag of the stored pointer, so the retag through it and the write after it are
//! checked. Miri: no UB.
use std::cell::Cell;

#[kani::proof]
#[kani::unwind(3)]
fn control_ok_unknown_parent_wildcard_tree_no_loop_contract() {
    let mut x = 0u8;
    let p: *mut u8 = &raw mut x;
    let addr = p.expose_provenance();
    let w: &mut u8 = unsafe { &mut *core::ptr::with_exposed_provenance_mut::<u8>(addr) };
    *w = 1;
    let q: *mut u8 = p;
    let qr: &*mut u8 = &q;
    core::hint::black_box(qr);
    let mut i = 0u8;
    while i < 1 {
        i += 1;
    }
    let c: &Cell<u8> = unsafe { &*(*qr as *const Cell<u8>) };
    core::hint::black_box(c as *const Cell<u8>);
    unsafe { *p = 3 };
}
