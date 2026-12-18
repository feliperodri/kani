// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract writes both halves of one array, protected arguments of its function;
//! after the loop the function writes the last byte of the first half through a pointer derived
//! from the second half. The first half is protected and initialized there (the loop wrote it),
//! so that foreign write is undefined behavior: the head lets the first half become initialized
//! at its own bytes.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

fn revswap(a: &mut [u8], b: &mut [u8], n: usize) {
    let mut i = 0;
    #[kani::loop_invariant(i <= n)]
    #[kani::loop_modifies(
        &i,
        std::ptr::slice_from_raw_parts_mut(a.as_mut_ptr(), n),
        std::ptr::slice_from_raw_parts_mut(b.as_mut_ptr(), n)
    )]
    while i < n {
        let t = a[i];
        a[i] = b[n - 1 - i];
        b[n - 1 - i] = t;
        i += 1;
    }
    let pb = b.as_mut_ptr();
    unsafe { *pb.sub(1) = 0 };
}

#[kani::proof]
fn ub_loop_contract_protected_half_written_after() {
    let mut arr: [u8; 4] = kani::any();
    let (a, b) = arr.split_at_mut(2);
    revswap(a, b, 2);
}
