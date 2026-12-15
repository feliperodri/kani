// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! After the head of a loop with a contract, the end of the protector of a reference of the
//! allocation's own tree, while a slot may hold the tag of a reference made from a pointer created
//! from an integer. The head copies the exposed tags from where the loop started, so the checks
//! cannot tell which tags the loop exposed: the protector end, whose access depends on them for a
//! tag of a wildcard tree, is undecided. Miri: no UB.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn f(a: &mut u8) {
    *a = 1;
}

#[kani::proof]
fn ok_loop_contract_protector_end_wildcard_slot() {
    let mut x = 0u8;
    let p: *mut u8 = &raw mut x;
    let addr = p.expose_provenance();
    let w: &u8 = unsafe { &*core::ptr::with_exposed_provenance::<u8>(addr) };
    let v = *w;
    let mut i = 0u8;
    #[kani::loop_invariant(i <= 1)]
    #[kani::loop_modifies(&i)]
    while i < 1 {
        i += 1;
    }
    f(unsafe { &mut *p });
    core::hint::black_box(v);
}
