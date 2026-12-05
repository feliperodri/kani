// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts

// The control of `ub_exposed_other_allocation_loop_contract`: `a` itself is exposed before the
// loop, so every iteration may write it through a pointer created from its address, and the
// check that an exposed pointer allows the write succeeds. The harness stays inconclusive: an
// arbitrary iteration of a loop with a contract may have exposed pointers whose tags the checks
// do not know (`aliasing_loop_head`), so the write fails as unsupported, as before this change.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn ok_exposed_loop_contract() {
    let mut a = 0u8;
    let mut b = 0u8;
    let _ = (&raw mut b).expose_provenance();
    let addr = (&raw mut a).expose_provenance();
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &a)]
    while i < 2 {
        let p = std::ptr::with_exposed_provenance_mut::<u8>(addr);
        unsafe { *p = 1 };
        i += 1;
    }
    let _ = std::hint::black_box(&raw const b);
}
