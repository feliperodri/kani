// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract that writes every byte of an array through offsets of one raw pointer.
//! The writes go through pointers derived from the root's pointer, so its root counts for the
//! whole array: limited to the pointee of the root's pointer, the first byte, it would let the
//! head assume that the loop leaves the other bytes alone, and the check where each iteration
//! ends would fail.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn fill(p: *mut u8, n: usize) {
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= n)]
    while i < n {
        unsafe { *p.add(i) = 1 };
        i += 1;
    }
}

#[kani::proof]
fn ok_loop_contract_raw_root_offsets() {
    let mut a = [0u8; 4];
    fill(a.as_mut_ptr(), 4);
}
