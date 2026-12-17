// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! As `alias_invariant_byte_range_slice`, with `r` a slice of length 2, which covers the byte
//! that the raw parent writes: the clause `usable_wr(&r)` is false where an iteration ends, and
//! fails (nothing uses `r` after the loop: Miri passes).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn byte_range_covered() {
    let n: u8 = kani::any();
    let mut a = [0u8; 2];
    let pa: *mut [u8; 2] = &raw mut a;
    let p = pa as *mut u8;
    let r: &mut [u8] = unsafe { core::slice::from_raw_parts_mut(p, 2) };
    r[0] = 1;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::usable_wr(&r))]
    #[kani::loop_modifies(&i, pa)]
    while i < n {
        unsafe { *p.add(1) = i };
        i += 1;
    }
}
