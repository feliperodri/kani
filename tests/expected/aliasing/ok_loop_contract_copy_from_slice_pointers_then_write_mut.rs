// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A loop that only copies an array of pointers into another array of the loop's with
//! `copy_from_slice`, while a mutable reference to another local is written before and after it:
//! no undefined behavior, as in Miri. The copy stores the pointers in the array that the loop
//! passes it, so it is no load of a pointer that could make the head freeze the mutable
//! reference.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
#![allow(unused)]

#[kani::proof]
fn ok_loop_contract_copy_from_slice_pointers_then_write_mut() {
    let mut x = 0u8;
    let m: &mut u8 = &mut x;
    *m = 1;
    let y = 3u8;
    let src: [*const u8; 2] = [&y, &y];
    let mut dst: [*const u8; 2] = [std::ptr::null(); 2];
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        dst.copy_from_slice(&src);
        i += 1;
    }
    *m = 2;
}
