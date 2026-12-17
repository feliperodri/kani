// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! As `alias_invariant_byte_range`, with byte 1 written before the loop: `usable_wr(&r)` holds
//! where the loop starts at `r`'s own byte (Miri passes).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn byte_range_entry() {
    let n: u8 = kani::any();
    let mut a = [0u8; 2];
    let p = &raw mut a as *mut u8;
    let r = unsafe { &mut *p };
    *r = 1;
    unsafe { *p.add(1) = 7 };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::usable_wr(&r))]
    #[kani::loop_modifies(&i)]
    while i < n {
        i += 1;
    }
    *r = 2;
}
