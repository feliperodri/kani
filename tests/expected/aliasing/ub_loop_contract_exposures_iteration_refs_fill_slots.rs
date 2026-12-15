// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract whose first iteration creates three references, exposes them, then
//! exposes `t1`, created before the loop; after the loop `t1` is exposed again, a write through
//! `p` disables `ra` and `ra` is read. Miri: UB. The first iteration's references fill the
//! exposure slots, which are free again at the head: letting the head keep the slots' exposure
//! would not reach the read either.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn ub_loop_contract_exposures_iteration_refs_fill_slots() {
    let mut a: u32 = 0;
    let p: *mut u32 = &raw mut a;
    let ra: &u32 = unsafe { &*p };
    let t1: &u32 = unsafe { &*p };
    let addr: usize = p.expose_provenance();
    let back: *mut u32 = core::ptr::with_exposed_provenance_mut(addr);
    core::hint::black_box(back);
    let mut i: u8 = 0;
    let mut acc: usize = 0;
    #[kani::loop_invariant(i <= 1)]
    #[kani::loop_modifies(&i, &acc)]
    while i < 1 {
        let n0: &u32 = unsafe { &*p };
        let n1: &u32 = unsafe { &*p };
        let n2: &u32 = unsafe { &*p };
        acc = acc.wrapping_add((n0 as *const u32).expose_provenance());
        acc = acc.wrapping_add((n1 as *const u32).expose_provenance());
        acc = acc.wrapping_add((n2 as *const u32).expose_provenance());
        acc = acc.wrapping_add((t1 as *const u32).expose_provenance());
        i += 1;
    }
    let x1 = (t1 as *const u32).expose_provenance();
    unsafe { *p = 7 };
    let v = *ra;
    core::hint::black_box((v, acc, x1));
}
