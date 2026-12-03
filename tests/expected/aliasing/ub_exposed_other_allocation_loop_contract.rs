// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts

// As `ub_exposed_other_allocation`, in a loop with a contract: the state an arbitrary iteration
// starts from only counts the exposures of `a` itself, so the exposure of `b` before the loop
// lets no pointer created from an integer access `a`.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn ub_exposed_other_allocation_loop_contract() {
    let mut a = 0u8;
    let mut b = 0u8;
    let _ = (&raw mut b).expose_provenance();
    let addr = (&raw mut a).addr();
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
