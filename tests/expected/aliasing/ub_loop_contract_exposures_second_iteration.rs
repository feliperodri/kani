// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! Two references exposed before a loop with a contract, then a write through `p` disables `ra`.
//! The loop's first iteration exposes a third reference, its second a fourth and reads `ra`.
//! Miri: UB in the second iteration. The program creates a pointer from an integer, so the
//! checks run with exposure slots: a run follows the first iteration's exposure only with the
//! third reference in the last exposure slot, which is unexposed again at the head, and a run
//! that stopped at the fourth exposure after the head would never reach the read.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn ub_loop_contract_exposures_second_iteration() {
    let mut a: u32 = 0;
    let p: *mut u32 = &raw mut a;
    let ra: &u32 = unsafe { &*p };
    let q1: &u32 = unsafe { &*p };
    let q2: &u32 = unsafe { &*p };
    let q3: &u32 = unsafe { &*p };
    let q4: &u32 = unsafe { &*p };
    let addr: usize = p.expose_provenance();
    let back: *mut u32 = core::ptr::with_exposed_provenance_mut(addr);
    core::hint::black_box(back);
    let mut i: u8 = 0;
    let mut acc: usize = 0;
    let x1 = (q1 as *const u32).expose_provenance();
    let x2 = (q2 as *const u32).expose_provenance();
    unsafe { *p = 7 };
    let mut v: u32 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &acc, &v)]
    while i < 2 {
        if i == 0 {
            acc = acc.wrapping_add((q3 as *const u32).expose_provenance());
        } else {
            acc = acc.wrapping_add((q4 as *const u32).expose_provenance());
            v = *ra;
        }
        i += 1;
    }
    core::hint::black_box((v, acc, x1, x2));
}
