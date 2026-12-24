// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The functions that open and close the evaluation of a contract clause are public, for the
// brackets that the loop contract macros write, but a call of them turns no specification mode
// on, in which the checks would neither check nor record accesses: a harness that brackets a
// write with them is checked as without them (`control_ub_clause_brackets`). In the program, the
// write through `px` disables `s`, and the read of `s` is undefined behavior in Tree Borrows.

#[kani::proof]
fn bracketed() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    kani::internal::enter_contract_clause();
    unsafe { *px = 1 };
    kani::internal::exit_contract_clause();
    let _w = *s;
}
