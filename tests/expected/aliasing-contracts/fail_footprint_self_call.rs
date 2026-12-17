// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A function that calls itself with an argument its precondition rejects (`2 <= 1`). Kani
//! detects the recursion and replaces the inner call by the function's contract, whose
//! precondition check fails there: the proof does not verify. (The body's write through a
//! read-only footprint is behind that call.)

#[kani::requires(n <= 1)]
#[kani::modifies(p)]
#[kani::footprint(rd(p))]
unsafe fn descend(p: *mut u8, n: u8) -> u8 {
    if n == 1 {
        return unsafe { descend(p, 2) };
    }
    if n == 2 {
        unsafe { *p = 9 };
        return 0;
    }
    unsafe { *p }
}

#[kani::proof_for_contract(descend)]
fn check_descend() {
    let mut a: u8 = kani::any();
    let _ = unsafe { descend(&raw mut a, kani::any()) };
}
