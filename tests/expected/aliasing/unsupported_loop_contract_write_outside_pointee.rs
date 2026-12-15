// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract that writes the last byte of the first half of an array through a
//! pointer it derives from the second half, outside that half's bytes, which Tree Borrows allows
//! while nothing accessed the byte through the first half; that half is not used again.
//! The second half's root counts only at its own bytes, so the head keeps the first half's
//! permission at that byte; the check where the iteration ends finds it changed, and the loop is
//! inconclusive rather than verified.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn unsupported_loop_contract_write_outside_pointee() {
    let mut arr: [u8; 4] = kani::any();
    let (a, b) = arr.split_at_mut(2);
    let n = 2;
    let mut i = 0;
    #[kani::loop_invariant(i <= n)]
    #[kani::loop_modifies(&i, std::ptr::slice_from_raw_parts_mut(a.as_mut_ptr(), n))]
    while i < n {
        let pb = b.as_mut_ptr();
        unsafe { *pb.sub(1) = 0 };
        i += 1;
    }
}
