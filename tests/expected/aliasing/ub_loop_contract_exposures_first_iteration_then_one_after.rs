// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! As `ub_loop_contract_exposures_first_iteration_then_after`, with one exposure after the loop:
//! one more tag than the exposure slots the first iteration fills. Miri: UB.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn ub_loop_contract_exposures_first_iteration_then_one_after() {
    let mut a: u32 = 0;
    let p: *mut u32 = &raw mut a;
    let ra: &u32 = unsafe { &*p };
    let q1: &u32 = unsafe { &*p };
    let q2: &u32 = unsafe { &*p };
    let q3: &u32 = unsafe { &*p };
    let q4: &u32 = unsafe { &*p };
    let q5: &u32 = unsafe { &*p };
    let addr: usize = p.expose_provenance();
    let back: *mut u32 = core::ptr::with_exposed_provenance_mut(addr);
    core::hint::black_box(back);
    let mut i: u8 = 0;
    let mut acc: usize = 0;
    #[kani::loop_invariant(i <= 1)]
    #[kani::loop_modifies(&i, &acc)]
    while i < 1 {
        acc = acc.wrapping_add((q1 as *const u32).expose_provenance());
        acc = acc.wrapping_add((q2 as *const u32).expose_provenance());
        acc = acc.wrapping_add((q3 as *const u32).expose_provenance());
        i += 1;
    }
    let x4 = (q4 as *const u32).expose_provenance();
    let x5 = 0usize;
    unsafe { *p = 7 };
    let v = *ra;
    core::hint::black_box((v, acc, x4, x5));
}
