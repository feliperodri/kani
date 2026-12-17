// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A recursive footprint proof (`#[kani::recursion]`) whose inner call is the footprint stub. The
//! footprint (`rd(p)`) is wrong: the body writes `*p` after the inner call (undefined behavior in
//! Miri through a pointer derived from a shared reference). The precondition assumes `false` for
//! the inner call only (`n == 1`). The stub of the inner call starts before its precondition, so
//! its checks of an inner call (its clauses may assume) fail and the proof does not verify.

#[kani::requires(n != 1 || { kani::assume(false); true })]
#[kani::footprint(rd(p))]
#[kani::recursion]
unsafe fn f(p: *mut u8, n: u8) {
    if n > 0 {
        unsafe { f(p, n - 1) };
    }
    unsafe { *p = 1 };
}

#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    unsafe { f(&raw mut a, 2) };
}
