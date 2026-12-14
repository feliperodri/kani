// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The functions that open and close a contract clause's specification mode, in which the checks
// neither check nor record accesses, are private to Kani: a harness that brackets a write with
// them does not compile. (In the program, the write through `px` disables `s`, and the read of
// `s` is undefined behavior in Tree Borrows.)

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
