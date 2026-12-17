// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract reads the first byte of the second half of an array through a pointer
//! it derives from the first half, a protected argument of its function, outside that half's
//! bytes, which Tree Borrows allows. The read initializes the first half there, but its root
//! counts only at its own bytes, so the head assumed no access of the loop initializes it at that
//! byte; the check where the iteration ends finds it initialized, and the loop is inconclusive
//! rather than verified.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

fn read_past(a: &mut [u8], n: usize) -> u8 {
    let mut i = 0;
    let mut v = 0;
    #[kani::loop_invariant(i <= n)]
    #[kani::loop_modifies(&i, &v)]
    while i < n {
        let pa = a.as_mut_ptr();
        v = unsafe { *pa.add(2) };
        i += 1;
    }
    v
}

#[kani::proof]
fn unsupported_loop_contract_reads_outside_protected_half() {
    let mut arr: [u8; 4] = kani::any();
    let (a, _b) = arr.split_at_mut(2);
    let _ = read_past(a, 2);
}
