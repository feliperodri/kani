// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! The statements of `ub_loop_contract_exposures_first_iteration_then_after` without the loop:
//! five references exposed, then a write through `p` disables `ra` and `ra` is read. Miri: UB.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn control_ub_exposures_no_loop() {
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
    acc = acc.wrapping_add((q1 as *const u32).expose_provenance());
    acc = acc.wrapping_add((q2 as *const u32).expose_provenance());
    acc = acc.wrapping_add((q3 as *const u32).expose_provenance());
    i += 1;
    let x4 = (q4 as *const u32).expose_provenance();
    let x5 = (q5 as *const u32).expose_provenance();
    unsafe { *p = 7 };
    let v = *ra;
    core::hint::black_box((v, acc, x4, x5));
}
