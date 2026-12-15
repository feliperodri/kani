// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract whose first iteration exposes three references, two more exposed
//! after the loop, then a write through `p` disables `ra` and `ra` is read. Miri: UB. The program
//! creates a pointer from an integer, so the checks run with exposure slots. CBMC checks the loop
//! by running its first iteration, then the checked one: the exposure slots the first iteration
//! needs are unexposed again at the head, and a run that stopped at an exposure its slots cannot
//! follow after the head would never reach the read.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn ub_loop_contract_exposures_first_iteration_then_after() {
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
    let x5 = (q5 as *const u32).expose_provenance();
    unsafe { *p = 7 };
    let v = *ra;
    core::hint::black_box((v, acc, x4, x5));
}
