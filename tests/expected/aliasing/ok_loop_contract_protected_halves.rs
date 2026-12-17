// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! Two disjoint halves of one array, passed to a function whose loop with a contract swaps their
//! elements, so both halves are protected while it runs. At a byte of one half only that half
//! reaches the byte, so the head keeps the other half uninitialized there: the loop's writes
//! through the first half are no foreign writes to an initialized protected reference.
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
}

#[kani::proof]
fn ok_loop_contract_protected_halves() {
    let mut arr: [u8; 4] = kani::any();
    let (a, b) = arr.split_at_mut(2);
    revswap(a, b, 2);
    a[0] = 1;
    b[0] = 2;
}
