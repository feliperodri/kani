// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop invariant that calls functions taking a reference: `<[u8]>::len`, which the loop's
//! condition calls too, and a function of the program. The invariant calls copies of them without
//! the checks, which the program never runs.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn mylen(s: &[u8]) -> usize {
    s.len()
}

#[kani::proof]
fn ok_loop_invariant_calls_len() {
    let a = [1u8, 2, 3, 4];
    let text: &[u8] = &a;
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= text.len() && i <= mylen(text))]
    while i < text.len() {
        i += 1;
    }
    assert!(i == 4);
}
