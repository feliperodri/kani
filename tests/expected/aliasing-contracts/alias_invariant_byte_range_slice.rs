// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! As `alias_invariant_byte_range`, with `r` a slice of length 1: the predicates take a slice's
//! length from its pointer (Miri passes).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn byte_range_slice() {
    let n: u8 = kani::any();
    let mut a = [0u8; 2];
    let pa: *mut [u8; 2] = &raw mut a;
    let p = pa as *mut u8;
    let r: &mut [u8] = unsafe { core::slice::from_raw_parts_mut(p, 1) };
    r[0] = 1;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::usable_wr(&r))]
    #[kani::loop_modifies(&i, pa)]
    while i < n {
        let _v = r[0];
        unsafe { *p.add(1) = i };
        i += 1;
    }
}
