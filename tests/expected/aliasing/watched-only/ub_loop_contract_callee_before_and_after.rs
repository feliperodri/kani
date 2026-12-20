// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! One function called before and after a loop with a contract, with undefined behavior at both
//! calls (Miri: UB at the first). Its checks are one property each for both calls: the report of
//! the first call has no label, the report of the second the loop's, from the label the run holds
//! when the access runs.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn clobber(p: *mut u8, r: &mut u8) {
    unsafe { *p = 1 };
    *r = 2;
}

#[kani::proof]
fn ub_loop_contract_callee_before_and_after() {
    let mut x = 0u8;
    let p = &raw mut x;
    clobber(p, unsafe { &mut *p });
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3)]
    while i < 3 {
        i += 1;
    }
    let mut y = 0u8;
    let q = &raw mut y;
    clobber(q, unsafe { &mut *q });
}
