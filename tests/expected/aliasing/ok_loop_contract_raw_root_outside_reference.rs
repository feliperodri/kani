// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract that reads, through a raw pointer, a byte of an array outside the range
//! of a protected reference into the same array, which the code after the loop writes. Every use
//! of the raw pointer in the loop accesses its pointee, so its root counts only at that byte: the
//! head keeps the reference's permissions at the bytes the loop does not touch.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn f(x: &mut [u8; 2], p: *mut u8) -> u8 {
    let q: *mut u8 = unsafe { p.add(2) };
    let mut s: u8 = 0;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &s)]
    while i < 2 {
        s = s.wrapping_add(unsafe { *q });
        i += 1;
    }
    x[0] = s;
    s
}

#[kani::proof]
fn ok_loop_contract_raw_root_outside_reference() {
    let mut arr = [0u8; 3];
    let p: *mut u8 = arr.as_mut_ptr();
    let x: &mut [u8; 2] = unsafe { &mut *(p as *mut [u8; 2]) };
    let _ = f(x, p);
}
